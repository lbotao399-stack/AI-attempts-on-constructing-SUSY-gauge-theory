#!/usr/bin/env python3
"""Exact checks supporting the complete fractional-convolution proof.

No floating gauge integral or finite representation sample is used to
infer an infinite-spectrum conclusion.  The written proof supplies that
conclusion.  These checks audit full matrix normalizations, multiplicities,
inequality directions, rational majorants, and every explicit constant.
"""
import json
from collections import Counter

import sympy as sym


counts = Counter()


def require(condition, group):
    if condition is not True and condition != sym.true:
        raise AssertionError(group)
    counts[group] += 1


def zero(matrix):
    return all(sym.simplify(value) == 0 for value in matrix)


def complete_spin(twice_spin):
    spin = sym.Rational(twice_spin, 2)
    dimension = twice_spin + 1
    third = sym.diag(*(spin - row for row in range(dimension)))
    raising = sym.zeros(dimension)
    for row in range(1, dimension):
        magnetic = spin - row
        raising[row - 1, row] = sym.sqrt(
            (spin - magnetic) * (spin + magnetic + 1)
        )
    lowering = raising.T
    return ((raising + lowering) / 2,
            (raising - lowering) / (2 * sym.I), third)


variable = sym.Symbol("variable")
for twice_original in range(4):
    original_spin = sym.Rational(twice_original, 2)
    original_dimension = twice_original + 1
    original = complete_spin(twice_original)
    for twice_multiplier in range(1, 5):
        multiplier_spin = sym.Rational(twice_multiplier, 2)
        multiplier_dimension = twice_multiplier + 1
        multiplier = complete_spin(twice_multiplier)
        dimension = original_dimension * multiplier_dimension
        total = tuple(
            sym.kronecker_product(original[a],
                                  sym.eye(multiplier_dimension))
            + sym.kronecker_product(sym.eye(original_dimension),
                                    multiplier[a])
            for a in range(3)
        )
        original_casimir = sym.kronecker_product(
            sum((value * value for value in original),
                sym.zeros(original_dimension)),
            sym.eye(multiplier_dimension),
        )
        total_casimir = sum(
            (value * value for value in total), sym.zeros(dimension)
        )
        require(zero(total[0] * total[1] - total[1] * total[0]
                     - sym.I * total[2]),
                "complete_tensor_lie_algebra")
        require(zero(original_casimir * total_casimir
                     - total_casimir * original_casimir),
                "original_and_total_casimir_commute")
        expected = sym.Integer(1)
        complete_dimension = 0
        for twice_total in range(abs(twice_original - twice_multiplier),
                                 twice_original + twice_multiplier + 1, 2):
            total_spin = sym.Rational(twice_total, 2)
            expected *= (variable - total_spin * (total_spin + 1)) ** (
                twice_total + 1
            )
            complete_dimension += twice_total + 1
            require(abs(total_spin - original_spin) <= multiplier_spin,
                    "every_coupled_spin_distance")
            require(2 * abs(total_spin - original_spin)
                    <= twice_multiplier,
                    "complete_adjacent_step_count")
        require(sym.expand(total_casimir.charpoly(variable).as_expr()
                           - expected) == 0,
                "all_tensor_eigenvalues_and_multiplicities")
        require(complete_dimension == dimension,
                "no_matrix_coordinate_lost")

angle, spin, beta = sym.symbols("angle spin beta", positive=True)
require(sym.simplify((3 * angle) ** 2 / (spin * angle / 2)
                     - 18 * angle / spin) == 0,
        "square_root_gap_ratio")
require(sym.simplify((18 * angle / spin).subs(angle, 2 * spin / beta)
                     - 36 / beta) == 0,
        "square_root_gap_constant")
nonnegative = sym.Symbol("nonnegative", nonnegative=True)
require(sym.expand((6 * spin - (2 * spin + 2))
                   .subs(spin, (1 + nonnegative) / 2))
        == 2 * nonnegative,
        "all_positive_spins_increment_argument")
for twice_original in range(1, 41):
    original_spin = sym.Rational(twice_original, 2)
    count = sum(1 for index in range(1, twice_original + 1)
                if sym.Integer(index) >= original_spin)
    require(count >= original_spin, "full_bessel_sum_tail_count")
require(sym.Integer(2) <= 36, "trivial_spin_gap_included")

exponent, argument = sym.symbols("exponent argument", positive=True)
derivative = 2 * exponent * argument * sym.exp(-exponent * argument ** 2)
require(sym.simplify(sym.diff(derivative, argument)
                     - 2 * exponent * sym.exp(-exponent * argument ** 2)
                     * (1 - 2 * exponent * argument ** 2)) == 0,
        "full_lipschitz_derivative")
require(sym.simplify(derivative.subs(
    argument, 1 / sym.sqrt(2 * exponent)
) ** 2 - 2 * exponent / sym.E) == 0,
        "exact_lipschitz_maximum")
require(sym.Rational(1) + 1 + sym.Rational(1, 2) > 2,
        "exponential_constant_bound")

pauli = (
    sym.Matrix([[0, 1], [1, 0]]),
    sym.Matrix([[0, -sym.I], [sym.I, 0]]),
    sym.diag(1, -1),
)
real = sym.symbols("real0:4", real=True)
imaginary = sym.symbols("imaginary0:4", real=True)
matrix = sym.Matrix(2, 2, [
    real[index] + sym.I * imaginary[index] for index in range(4)
])
traces = [sym.trace(-sym.I * value * matrix / 2) for value in pauli]
trace_norm = sum(sym.expand(value * sym.conjugate(value))
                 for value in traces)
scalar_norm = sym.expand(sym.trace(matrix)
                         * sym.conjugate(sym.trace(matrix)) / 4)
full_norm = sym.expand(sym.trace(matrix.conjugate().T * matrix))
require(sym.expand(trace_norm + scalar_norm - full_norm / 2) == 0,
        "complete_complex_pauli_parseval")
require(sym.expand(trace_norm + scalar_norm - full_norm) != 0,
        "missing_two_column_normalization_rejected")
require(sym.Rational(1, 4) * sym.Rational(1, 2) * 2 * 6 ** 2 == 9,
        "original_clover_commutator_constant")
require((4 * sym.Rational(1, 2)) ** 2 == 4,
        "complete_four_leaf_initial_norm")

moment = sym.Symbol("moment", nonnegative=True)
denominator = 14400 * moment * (beta + 72 * moment) + 288
smoothing = beta / (2 * beta + 144 * denominator)
require(sym.simplify(sym.Rational(1, 2) - smoothing
                     - 72 * denominator / (2 * beta + 144 * denominator))
        == 0, "fractional_exponent_below_half")
require(sym.simplify(
    sym.Rational(1, 16) / denominator - 9 * smoothing / beta
    - beta / (8 * denominator * (2 * beta + 144 * denominator))
) == 0, "full_clover_commutator_quarter_floor")
require(sym.expand(
    2 * beta + 144 * denominator - 2073600 * beta * moment
) == 2 * beta + 149299200 * moment ** 2 + 41472,
        "fractional_exponent_moment_bound")
require(1 - sym.Rational(1, 2073600) >= sym.Rational(3, 4),
        "fractional_norm_survival")
require((sym.Rational(3, 4) - sym.Rational(1, 4)) ** 2
        == sym.Rational(1, 4), "uncertainty_after_commutator")
require(sym.simplify(1 / (2 * smoothing)
                     - 1 - 72 * denominator / beta) == 0,
        "exact_final_interpolation_exponent")
require(sym.expand(16 * denominator)
        == 230400 * beta * moment + 16588800 * moment ** 2 + 4608,
        "fully_expanded_scalar_base")
require(sym.expand(1 + 72 * denominator / beta)
        == 1 + 1036800 * moment + 74649600 * moment ** 2 / beta
        + 20736 / beta, "fully_expanded_scalar_exponent")

# Full two-atom spectral example.  At exponent 1/4 the left norm is 3/2;
# its square is strictly BELOW the product of the endpoint squared norms.
require(sym.Rational(3, 2) ** 2 < 2 * sym.Rational(5, 4),
        "spectral_holder_direction")
require(not (sym.Rational(3, 2) ** 2 >= 2 * sym.Rational(5, 4)),
        "reversed_interpolation_rejected")
require(sym.Rational(1, 4) / 4 == sym.Rational(1, 16),
        "scalar_floor_divided_by_initial_norm")

twice_multiplier = sym.Symbol("twice_multiplier", positive=True)
complete_summand = 384 * (twice_multiplier + 1) ** 3 / (
    twice_multiplier ** 2 * (twice_multiplier + 2) ** 3
)
require(sym.simplify(
    ((2 * spin + 1) ** 3 * 12 * spin / (spin * (spin + 1)) ** 3)
    .subs(spin, twice_multiplier / 2) - complete_summand
) == 0, "full_fourier_commutator_multiplicity")
positive_polynomial = sym.expand(
    twice_multiplier * (twice_multiplier + 2) ** 3
    - (twice_multiplier + 1) ** 4
)
require(positive_polynomial
        == 2 * twice_multiplier ** 3 + 6 * twice_multiplier ** 2
        + 4 * twice_multiplier - 1,
        "complete_series_majorant_polynomial")
require(sym.expand(positive_polynomial.subs(
    twice_multiplier, nonnegative + 1
)) == 2 * nonnegative ** 3 + 12 * nonnegative ** 2
        + 22 * nonnegative + 11,
        "all_positive_series_terms_majorized")
require(sym.simplify(1 / (twice_multiplier * (twice_multiplier + 1))
                     - 1 / twice_multiplier
                     + 1 / (twice_multiplier + 1)) == 0,
        "entire_series_telescopes")
require(384 * 886653 == 340474752,
        "full_mass_frame_commutator_constant")
require(2 * 340474752 + 3 == 680949507,
        "complete_mass_frame_clover_commutator")
require(680949507 ** 2 == 463692231083543049,
        "exact_commutator_square")
require(208 * 680949507 ** 2 == 96447984065376954192,
        "mass_frame_fractional_denominator")
require(104 * 680949507 ** 2 == 48223992032688477096,
        "mass_frame_final_exponent")
require(14400 * 208 * 680949507 ** 2
        == 1388850970541428140364800,
        "mass_frame_moment_survival_denominator")

mass_smoothing = beta / (
    2 * beta + 96447984065376954192 * denominator
)
require(sym.simplify(
    sym.Rational(1, 2) - mass_smoothing
    - 48223992032688477096 * denominator
    / (2 * beta + 96447984065376954192 * denominator)
) == 0, "mass_frame_fractional_exponent_below_half")
require(sym.simplify(
    sym.Rational(1, 104) / denominator
    - 2 * 680949507 ** 2 * mass_smoothing / beta
    - beta / (52 * denominator
              * (2 * beta + 96447984065376954192 * denominator))
) == 0, "mass_frame_commutator_quarter_floor")
require(sym.expand(
    2 * beta + 96447984065376954192 * denominator
    - 1388850970541428140364800 * beta * moment
) == 2 * beta
        + 96447984065376954192 * (1036800 * moment ** 2 + 288),
        "mass_frame_fractional_exponent_moment_bound")
require(sym.Rational(2, 13) * sym.Rational(1, 4)
        == sym.Rational(1, 26), "mass_frame_surviving_norm")
require(sym.Rational(1, 26) / 8 == sym.Rational(1, 208),
        "mass_frame_floor_divided_by_initial_norm")
require(sym.simplify(1 / (2 * mass_smoothing)
                     - 1 - 48223992032688477096 * denominator / beta)
        == 0, "mass_frame_exact_interpolation_exponent")

for exact_beta in (sym.Integer(1), sym.Rational(3, 2), sym.Integer(4),
                   sym.Integer(100), sym.Integer(100000)):
    for exact_moment in (sym.Integer(0), sym.Rational(1, 10),
                         sym.Integer(1), sym.Integer(100),
                         sym.Integer(3000)):
        substitution = {beta: exact_beta, moment: exact_moment}
        exact_denominator = denominator.subs(substitution)
        exact_smoothing = smoothing.subs(substitution)
        exact_mass_smoothing = mass_smoothing.subs(substitution)
        require(0 < exact_smoothing < sym.Rational(1, 2),
                "scalar_full_moment_rational_examples")
        require(9 * exact_smoothing / exact_beta
                <= sym.Rational(1, 16) / exact_denominator,
                "scalar_rational_commutator_examples")
        require(exact_smoothing * exact_moment
                <= sym.Rational(1, 2073600),
                "scalar_rational_survival_examples")
        require(0 < exact_mass_smoothing < sym.Rational(1, 2),
                "mass_full_moment_rational_examples")
        require(2 * 680949507 ** 2 * exact_mass_smoothing / exact_beta
                <= sym.Rational(1, 104) / exact_denominator,
                "mass_rational_commutator_examples")
        require(exact_mass_smoothing * exact_moment
                <= sym.Rational(1, 1388850970541428140364800),
                "mass_rational_survival_examples")

print(json.dumps({
    "status": "passed",
    "total_exact_assertions": sum(counts.values()),
    "groups": dict(sorted(counts.items())),
    "scope": "exact complete finite tensor, trace, rational inequality, "
             "interpolation-direction and series-majorant checks; "
             "the infinite-spectrum proof is in the companion manuscript; "
             "no interacting gauge integral or Ward-sign score claim",
}, indent=2))
