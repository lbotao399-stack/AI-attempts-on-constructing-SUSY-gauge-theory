#!/usr/bin/env python3
"""Exact finite checks for free_reference_bridge.md; Python standard library.

This checks rational margins, finite centred character identities, complete
finite alias relabellings, and full 12-coordinate Clifford light-cone matrices.
The uniform analytic theorem is proved in the companion note, not by sampling.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
COUNTS: Counter[str] = Counter()


def require(condition: bool, name: str) -> None:
    if not condition:
        raise ArithmeticError(name)
    COUNTS[name] += 1


def as_fraction(value: Fraction) -> str:
    return str(value.numerator) + "/" + str(value.denominator)


def rational_budgets() -> dict[str, str]:
    width = Fraction(1, 2**24)
    near = Fraction(1, 32)
    nonprincipal_margin = 4 - near - 8 * near / (1 - near)
    principal_operator = 4 * near * (1 + near / 2) / (1 - near)
    nonprincipal_sum = Fraction(1, 2) + Fraction(1, 3) / (1 - 4 * near)
    zero_alias_change = 4 * near / (1 - 4 * near)
    cancellation_change = zero_alias_change + principal_operator * nonprincipal_sum
    fine_relative_change = 1024 * width / (1 - width)
    full_covariance_change = (
        512 * width / (1 - 4 * width)
        + 262144 * width / ((1 - 4 * width) * (1 - width))
    )
    full_dirac_bound = Fraction(3, 1) / (1 - Fraction(3, 32))
    budgets = {
        "strip_width": width,
        "nonprincipal_inverse_margin_times_L": nonprincipal_margin,
        "principal_operator_bound": principal_operator,
        "contact_plus_nonprincipal_bound": nonprincipal_sum,
        "zero_alias_weight_change": zero_alias_change,
        "cancellation_matrix_change": cancellation_change,
        "fine_inverse_relative_change": fine_relative_change,
        "full_covariance_change": full_covariance_change,
        "full_dirac_bound": full_dirac_bound,
        "near_zero_dirac_bound": Fraction(3, 2) * principal_operator,
    }
    require(nonprincipal_margin == Fraction(3681, 992), "budget_equalities")
    require(nonprincipal_margin > 3, "strict_budget_inequalities")
    require(principal_operator == Fraction(65, 496), "budget_equalities")
    require(nonprincipal_sum == Fraction(37, 42), "budget_equalities")
    require(zero_alias_change == Fraction(1, 7), "budget_equalities")
    require(cancellation_change == Fraction(5381, 20832), "budget_equalities")
    require(cancellation_change < Fraction(1, 3), "strict_budget_inequalities")
    require(Fraction(1, 1) / (1 - cancellation_change) < Fraction(3, 2),
            "strict_budget_inequalities")
    require(fine_relative_change == Fraction(1024, 16777215), "budget_equalities")
    require(fine_relative_change < Fraction(1, 2), "strict_budget_inequalities")
    require(full_covariance_change == Fraction(1101659111296, 70368723206145),
            "budget_equalities")
    require(full_covariance_change < Fraction(1, 32), "strict_budget_inequalities")
    require(full_dirac_bound == Fraction(96, 29), "budget_equalities")
    require(full_dirac_bound < 4, "strict_budget_inequalities")
    require(Fraction(3, 2) * principal_operator == Fraction(195, 992),
            "budget_equalities")
    require(Fraction(195, 992) < 1, "strict_budget_inequalities")
    require(Fraction(1, 64) + width < near, "strict_budget_inequalities")
    require(200 < 15**2 and 130 < 15**2, "strict_budget_inequalities")
    require(8 + 8 * width / (1 - width) < 9, "strict_budget_inequalities")
    require(width / 2 - width / 4 == Fraction(1, 2**26), "budget_equalities")
    require(3 + Fraction(7 * 4 + 4**2, 2) == 25, "budget_equalities")
    require(Fraction(1, 2) * 2 * 3 * 4 * 4 == 48, "rooted_bilinear_count")
    require(48 * 15 == 720, "rooted_bilinear_count")
    return {name: as_fraction(value) for name, value in budgets.items()}


def cyclotomic_reduction(coefficients: list[int], level: int) -> tuple[int, ...]:
    """Reduce modulo Phi_{3^j}(T) = T^(2L/3) + T^(L/3) + 1."""
    degree = 2 * level // 3
    coefficients = list(coefficients) + [0] * max(0, degree - len(coefficients))
    for exponent in range(len(coefficients) - 1, degree - 1, -1):
        value = coefficients[exponent]
        if value:
            coefficients[exponent] = 0
            coefficients[exponent - degree] -= value
            coefficients[exponent - degree + level // 3] -= value
    return tuple(coefficients[:degree])


def complete_character_checks() -> list[dict[str, int]]:
    records = []
    for level in (3, 9, 27, 81):
        half = (level - 1) // 2
        digits = tuple(range(-half, half + 1))
        require(tuple(-x for x in reversed(digits)) == digits, "filter_parity")
        characters = {}
        for frequency in range(-level + 1, level):
            coefficients = [0] * level
            for alias in digits:
                coefficients[(alias * frequency) % level] += 1
            reduced = cyclotomic_reduction(coefficients, level)
            target = (level if frequency == 0 else 0,) + (0,) * (2 * level // 3 - 1)
            require(reduced == target, "complete_character_sums")
            characters[frequency] = reduced[0]

        # The entire analytic square: no conjugation appears in this identity.
        analytic_coefficients = defaultdict(Fraction)
        # Hermitian absolute-square identity keeps both the real-phase power
        # and the imaginary-exponential power before orthogonality.
        hermitian_coefficients = defaultdict(Fraction)
        for first in digits:
            for second in digits:
                analytic_coefficients[first + second] += Fraction(
                    characters[first + second], level**2
                )
                hermitian_coefficients[(first - second, first + second)] += Fraction(
                    characters[first - second], level**2
                )
                require(characters[first - second] == (level if first == second else 0),
                        "filter_pair_orthogonality")
                require(characters[first + second] == (level if first == -second else 0),
                        "filter_pair_orthogonality")
        analytic_coefficients = {k: v for k, v in analytic_coefficients.items() if v}
        hermitian_coefficients = {k: v for k, v in hermitian_coefficients.items() if v}
        require(analytic_coefficients == {0: Fraction(1)}, "analytic_square_normalizations")
        require(
            hermitian_coefficients == {(0, 2 * digit): Fraction(1, level) for digit in digits},
            "complete_absolute_square_identities",
        )
        # The four-dimensional filters are the tensor product of these complete
        # one-dimensional finite polynomials, as proved in the note.
        records.append({
            "L": level,
            "one_dimensional_aliases": len(digits),
            "one_dimensional_ordered_digit_pairs": len(digits)**2,
            "four_dimensional_aliases_in_tensor_identity": level**4,
        })
    return records


def all_finite_alias_edges() -> list[dict[str, int]]:
    records = []
    for level in (3, 9, 27):
        half = (level - 1) // 2
        digits = tuple(range(-half, half + 1))
        total = 0
        nonprincipal = 0
        edge_checks = 0
        principal_cube_checks = 0
        # Every four-dimensional alias is enumerated, including all torus edges.
        for alias in itertools.product(digits, repeat=4):
            total += 1
            require(all(-half <= component <= half for component in alias),
                    "full_four_dimensional_aliases")
            if any(alias):
                nonprincipal += 1
                require(max(abs(component) for component in alias) >= 1,
                        "nonprincipal_alias_separations")
            for direction in range(4):
                # Twice the real coarse momentum divided by pi is tested at
                # -2,-1,0,1,2. The continuum inequality is proved in the note.
                for doubled_real in (-2, -1, 0, 1, 2):
                    fine_numerator = doubled_real + 4 * alias[direction]
                    require(abs(fine_numerator) >= abs(doubled_real),
                            "fine_representative_length_checks")
                    require(abs(fine_numerator) <= 2 * level,
                            "fine_principal_cube_checks")
                    principal_cube_checks += 1
                for sign in (-1, 1):
                    raw = alias[direction] + sign
                    relabelled = (raw + half) % level - half
                    wrap = (raw - relabelled) // level
                    target = list(alias)
                    target[direction] = relabelled
                    restored = list(target)
                    restored[direction] = (relabelled - sign + half) % level - half
                    require(tuple(restored) == alias and raw == relabelled + level * wrap,
                            "torus_edge_alias_bijections")
                    edge_checks += 1
        require(total == level**4 and nonprincipal == level**4 - 1,
                "full_alias_cardinalities")
        records.append({
            "L": level,
            "enumerated_four_dimensional_aliases": total,
            "enumerated_nonprincipal_aliases": nonprincipal,
            "oriented_torus_edge_relabellings": edge_checks,
            "real_representative_grid_checks": principal_cube_checks,
        })
    return records


class ExactRadicals:
    """Q[alpha,beta,i] with alpha²=2n+1, beta²=2n-3, i²=-1.

    A zero coefficient vector is an exact identity under the specified complex
    embedding. No numerical square root or floating point operation is used.
    """

    def __init__(self, integer: int):
        self.squares = (Fraction(2 * integer + 1), Fraction(2 * integer - 3), Fraction(-1))
        self.zero = (Fraction(0),) * 8
        self.one = (Fraction(1),) + (Fraction(0),) * 7
        self.factors = {}
        for left in range(8):
            for right in range(8):
                factor = Fraction(1)
                shared = left & right
                for bit in range(3):
                    if shared & (1 << bit):
                        factor *= self.squares[bit]
                self.factors[left, right] = factor

    def rational(self, value: Fraction | int) -> tuple[Fraction, ...]:
        return (Fraction(value),) + (Fraction(0),) * 7

    def basis(self, index: int, scale: Fraction | int = 1) -> tuple[Fraction, ...]:
        values = [Fraction(0)] * 8
        values[index] = Fraction(scale)
        return tuple(values)

    def add(self, left, right):
        return tuple(a + b for a, b in zip(left, right))

    def neg(self, value):
        return tuple(-entry for entry in value)

    def scale(self, value, coefficient):
        return tuple(Fraction(coefficient) * entry for entry in value)

    def multiply(self, left, right):
        values = [Fraction(0)] * 8
        for first, left_value in enumerate(left):
            if not left_value:
                continue
            for second, right_value in enumerate(right):
                if right_value:
                    values[first ^ second] += (
                        left_value * right_value * self.factors[first, second]
                    )
        return tuple(values)

    def conjugate(self, value):
        return tuple(-entry if index & 4 else entry for index, entry in enumerate(value))


def identity(size, algebra):
    return [[algebra.one if row == column else algebra.zero
             for column in range(size)] for row in range(size)]


def matrix_add(left, right, algebra):
    return [[algebra.add(a, b) for a, b in zip(first, second)]
            for first, second in zip(left, right)]


def matrix_scale(matrix, coefficient, algebra):
    return [[algebra.scale(value, coefficient) for value in row] for row in matrix]


def matrix_scalar(matrix, coefficient, algebra):
    return [[algebra.multiply(value, coefficient) for value in row] for row in matrix]


def matrix_multiply(left, right, algebra):
    result = [[algebra.zero for _ in right[0]] for _ in left]
    for row in range(len(left)):
        for middle in range(len(right)):
            if left[row][middle] == algebra.zero:
                continue
            for column in range(len(right[0])):
                if right[middle][column] != algebra.zero:
                    result[row][column] = algebra.add(
                        result[row][column],
                        algebra.multiply(left[row][middle], right[middle][column]),
                    )
    return result


def matrix_tensor(left, right, algebra):
    return [
        [algebra.multiply(left[row // len(right)][column // len(right[0])],
                          right[row % len(right)][column % len(right[0])])
         for column in range(len(left[0]) * len(right[0]))]
        for row in range(len(left) * len(right))
    ]


def matrix_adjoint(matrix, algebra):
    return [[algebra.conjugate(matrix[column][row])
             for column in range(len(matrix))]
            for row in range(len(matrix[0]))]


def matrix_equal(left, right, name):
    require(len(left) == len(right) and len(left[0]) == len(right[0]),
            "matrix_dimension_checks")
    for left_row, right_row in zip(left, right):
        for first, second in zip(left_row, right_row):
            require(first == second, name)


def complete_light_cone_checks() -> list[dict[str, int | str]]:
    records = []
    for level in (3, 9, 27, 81):
        integer = 2**60 * level**2
        algebra = ExactRadicals(integer)
        zero, one, imaginary = algebra.zero, algebra.one, algebra.basis(4)
        sigma1 = [[zero, one], [one, zero]]
        sigma2 = [[zero, algebra.neg(imaginary)], [imaginary, zero]]
        sigma3 = [[one, zero], [zero, algebra.neg(one)]]
        gamma_spin = [matrix_tensor(sigma3, identity(2, algebra), algebra)]
        for sigma in (sigma1, sigma2, sigma3):
            gamma_spin.append(matrix_scale(matrix_tensor(sigma2, sigma, algebra), -1, algebra))
        gamma = [matrix_tensor(matrix, identity(3, algebra), algebra) for matrix in gamma_spin]
        charge_spin = matrix_tensor(
            sigma1, matrix_scalar(sigma2, imaginary, algebra), algebra
        )
        charge = matrix_tensor(charge_spin, identity(3, algebra), algebra)
        whole_identity = identity(12, algebra)
        for direction in range(4):
            matrix_equal(matrix_adjoint(gamma[direction], algebra), gamma[direction],
                         "full_clifford_hermiticity_entries")
            for other in range(4):
                anticommutator = matrix_add(
                    matrix_multiply(gamma[direction], gamma[other], algebra),
                    matrix_multiply(gamma[other], gamma[direction], algebra),
                    algebra,
                )
                matrix_equal(
                    anticommutator,
                    matrix_scale(whole_identity, 2 if direction == other else 0, algebra),
                    "full_clifford_anticommutator_entries",
                )
        matrix_equal(
            matrix_multiply(matrix_adjoint(charge, algebra), charge, algebra),
            whole_identity,
            "full_charge_unitarity_entries",
        )
        scalar_part = Fraction(1, integer * (integer - 1))
        scalar = matrix_scale(whole_identity, scalar_part, algebra)
        temporal = matrix_scalar(gamma[0], algebra.basis(1, Fraction(-1, integer)), algebra)
        spatial = matrix_scalar(gamma[1], algebra.basis(6, Fraction(1, integer - 1)), algebra)
        vector = matrix_add(temporal, spatial, algebra)
        wilson = matrix_add(scalar, vector, algebra)
        companion = matrix_add(scalar, matrix_scale(vector, -1, algebra), algebra)
        full_zero = matrix_scale(whole_identity, 0, algebra)
        matrix_equal(matrix_multiply(wilson, companion, algebra), full_zero,
                     "full_wilson_light_cone_zero_entries")
        matrix_equal(matrix_multiply(companion, wilson, algebra), full_zero,
                     "full_wilson_light_cone_zero_entries")
        trace_wilson = algebra.zero
        trace_companion = algebra.zero
        for index in range(12):
            trace_wilson = algebra.add(trace_wilson, wilson[index][index])
            trace_companion = algebra.add(trace_companion, companion[index][index])
        require(trace_wilson == algebra.rational(12 * scalar_part) != zero,
                "nonzero_full_light_cone_matrices")
        require(trace_companion == algebra.rational(12 * scalar_part) != zero,
                "nonzero_full_light_cone_matrices")
        scalar_identity = (
            scalar_part**2
            - Fraction(2 * integer + 1, integer**2)
            + Fraction(2 * integer - 3, (integer - 1)**2)
        )
        require(scalar_identity == 0, "exact_light_cone_scalar_identities")
        require(Fraction(2 * level**2, integer) == Fraction(1, 2**59),
                "light_cone_coordinate_equalities")
        require(Fraction(2 * level**2, integer) < Fraction(1, 2**48),
                "light_cone_inside_common_strip")
        require(Fraction(8 * level**2, integer - 1) < Fraction(1, 2**48),
                "light_cone_inside_common_strip")
        require(Fraction(1, 2**48) < Fraction(1, 32**2),
                "light_cone_inside_cancellation_polydisc")
        # Full colour identity: all three colour copies and all spinor entries
        # are retained in the 12 by 12 operations above.
        colour_allowed = [
            (spin_first, spin_second, colour)
            for spin_first in range(4) for spin_second in range(4) for colour in range(3)
        ]
        require(len(colour_allowed) == 48, "complete_bilinear_colour_spin_count")
        records.append({
            "L": level,
            "retained_spinor_coordinates": 4,
            "retained_adjoint_colours": 3,
            "full_matrix_dimension": 12,
            "nonzero_scalar_part": as_fraction(scalar_part),
            "coarse_temporal_imaginary_square_upper_bound": as_fraction(Fraction(1, 2**59)),
            "coarse_spatial_square_upper_bound": as_fraction(Fraction(8 * level**2, integer - 1)),
        })
    return records


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="Compare to the existing deterministic certificate without writing.")
    options = parser.parse_args()
    rational = rational_budgets()
    characters = complete_character_checks()
    aliases = all_finite_alias_edges()
    light_cones = complete_light_cone_checks()
    output = {
        "result": "PASS",
        "scope": (
            "Exact finite identities and rational inequalities only; all-step holomorphy, "
            "Fourier convergence and physical scope are proved in the companion note."
        ),
        "canonical_project_input": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "route_input": "17afe8b9a789252b287ff4faab11af546ad16052",
        "w4_input": {
            "commit": "6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f",
            "path": "n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md",
            "git_blob": "90f291c7c02118caeefe61dd9f6e2abd41f908fa",
            "sha256": "7a056952a99fd13145af35b82d5aa468bd80ee69598a092e9a1db077ad959237",
        },
        "w1_norm_input": {
            "commit": "f01793f6d1f7635210d5a1b0de8629b5596e675c",
            "path": "n1/research/october_route_20261125/w1_body_soul/README.md",
            "git_blob": "f39236ae0ceb8008c12fcfa7235fa62fb7f955bc",
            "definition": "Definition N",
        },
        "author_files": {
            "free_reference_bridge.md": sha256(HERE / "free_reference_bridge.md"),
            "free_reference_bridge_checks.py": sha256(Path(__file__).resolve()),
        },
        "arithmetic": "Python integers and fractions; exact eight-coordinate radical algebra",
        "rational_budgets": rational,
        "character_and_filter_checks": characters,
        "complete_alias_edge_checks": aliases,
        "complete_light_cone_checks": light_cones,
        "counts": dict(sorted(COUNTS.items())),
        "exclusions": [
            "No approximate spectrum or quadrature.",
            "No field, colour, spinor or momentum-alias deletion.",
            "No gauge-dependent interacting or signed-mass spatial theorem.",
            "No conditional-gauge mixing or physical source-normalization claim.",
            "No milestone or score change.",
        ],
    }
    encoded = json.dumps(output, indent=2, sort_keys=True) + "\n"
    destination = HERE / "free_reference_bridge_certificate.json"
    if options.check:
        if not destination.exists() or destination.read_text() != encoded:
            raise SystemExit("Certificate mismatch.")
    else:
        destination.write_text(encoded)
    print(json.dumps({
        "result": "PASS",
        "certificate": destination.name,
        "certificate_sha256": hashlib.sha256(encoded.encode()).hexdigest(),
        "author_files": output["author_files"],
        "counts": output["counts"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

