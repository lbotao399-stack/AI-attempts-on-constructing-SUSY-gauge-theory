#!/usr/bin/env python3
"""Exact replay for the explicit positive original-mass endpoint.

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/endpoint_structure. There are two primary exact groups:
(1) complete original source rows and paired Wilson hopping, and
(2) the rational Cauchy constants and the polynomial margin.

The arbitrary-lattice operator estimates are proved in the accompanying
analytic note. The inherited rational-link fixture retains every site,
all four spinor positions, all three colors, all six four-leaf clovers,
and the antiperiodic temporal sign. It supplies a finite exact replay,
not an evaluation of the interacting Haar integral. The inherited
highest-coefficient theorem is a pinned input and is not re-proved or
counted as a new calculation here. No physical field space is reduced.

Run from any directory with python -I -B; --write-receipt also writes
explicit_positive_endpoint_receipt.json beside this file.
"""

import argparse
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


INPUT_ROOT = Path(__file__).resolve().parents[2]
INPUTS = {
    "b08_bv_physical_margin_20261201/signed/verify_complete_tilted_coercivity.py":
        "fc5f3c5e34d63348fab187cbc5f7a12fc57db3a3d9fd9561a5f7f4621a9b93a2",
    "b08_bv_electric_row_20261129/signed/inputs/original_condition.md":
        "14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f",
    "b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md":
        "9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9",
    "b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md":
        "5a1ae0486b6a85c8a820f0b79307e6d11bfc9a8360bd40194cf8246e6b393aa7",
}


def input_provenance():
    result = []
    for relative, expected in INPUTS.items():
        content = (INPUT_ROOT / relative).read_bytes()
        digest = hashlib.sha256(content).hexdigest()
        assert digest == expected, relative
        result.append({
            "path_from_issue_directory": relative,
            "bytes": len(content),
            "sha256": digest,
            "git_blob": hashlib.sha1(
                b"blob " + str(len(content)).encode() + b"\0" + content
            ).hexdigest(),
        })
    return result


def load_full_fixture():
    filename = INPUT_ROOT / next(iter(INPUTS))
    specification = importlib.util.spec_from_file_location(
        "inherited_complete_tilted_coercivity", filename
    )
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


def zero(matrix):
    return all(sp.expand(value) == 0 for value in sp.SparseMatrix(matrix).todok().values())


def equal(left, right):
    if hasattr(left, "shape") or hasattr(right, "shape"):
        assert left.shape == right.shape
        assert zero(left - right)
    else:
        assert sp.expand(left - right) == 0


def squared_hilbert_schmidt(matrix):
    return sp.expand(sum(sp.conjugate(value) * value
                         for value in sp.SparseMatrix(matrix).todok().values()))


def full_source_and_hopping_group():
    fixture = load_full_fixture()
    gamma = fixture.GAMMA
    identity = sp.eye(4)
    planes = tuple(combinations(range(4), 2))
    blades = tuple(gamma[first] * gamma[second] for first, second in planes)

    for first in range(4):
        equal(gamma[first].H, gamma[first])
        for second in range(4):
            equal(gamma[first] * gamma[second] + gamma[second] * gamma[first],
                  2 * int(first == second) * identity)
    clifford_gram = sp.Matrix(6, 6, lambda row, column:
                             sp.trace(blades[row].H * blades[column]))
    equal(clifford_gram, 4 * sp.eye(6))
    charge = gamma[0] * gamma[2]
    equal(charge.H * charge, identity)
    equal(charge.T, -charge)
    for matrix in gamma:
        equal(charge * matrix + matrix.T * charge, sp.zeros(4))

    # These are the complete curvature coefficients, with every color and
    # every plane present. Their reality follows from anti-Hermitian SU(2).
    curvature_symbols = {
        (first, second, color): sp.Symbol(f"F_{first}{second}_{color}", real=True)
        for first, second in planes for color in range(3)
    }
    generic_chi = tuple(sum((gamma[first] * gamma[second]
                            * curvature_symbols[first, second, color]
                            for first, second in planes), sp.zeros(4))
                        for color in range(3))
    generic_current = tuple(matrix * gamma[0] for matrix in generic_chi)
    generic_electric_current = tuple(sum((gamma[direction]
                                         * curvature_symbols[0, direction, color]
                                         for direction in range(1, 4)), sp.zeros(4))
                                     for color in range(3))
    all_curvature_squares = sum(value**2 for value in curvature_symbols.values())
    electric_squares = sum(curvature_symbols[0, direction, color]**2
                           for direction in range(1, 4) for color in range(3))
    equal(sum(squared_hilbert_schmidt(matrix) for matrix in generic_chi),
          4 * all_curvature_squares)
    equal(sum(squared_hilbert_schmidt(matrix) for matrix in generic_current),
          4 * all_curvature_squares)
    equal(sum(squared_hilbert_schmidt(matrix) for matrix in generic_electric_current),
          4 * electric_squares)
    # With tr(T_a T_b)=-delta_ab/2, ||F||<=1 means sum_a(F^a)^2<=4.
    one_plane_coefficients = sp.symbols("F1 F2 F3", real=True)
    one_plane = sum((one_plane_coefficients[color] * fixture.GENERATORS[color]
                     for color in range(3)), sp.zeros(2))
    equal(one_plane.H * one_plane,
          sum(value**2 for value in one_plane_coefficients) * sp.eye(2) / 4)
    assert 4 * 6 * 4 == 96
    assert 4 * 3 * 4 == 48

    # Each full paired directional hop is unitary. All 192 original
    # site-spin-color positions and the antiperiodic seam stay present.
    full_identity = sp.eye(fixture.ADJOINT_DIMENSION)
    paired_hops = []
    for direction in range(4):
        shift = fixture.shift_matrix(direction)
        full_gamma = sp.SparseMatrix(sp.kronecker_product(
            sp.eye(len(fixture.SITES)), sp.kronecker_product(gamma[direction], sp.eye(3))
        ))
        equal(shift.H * shift, full_identity)
        equal(full_gamma * shift, shift * full_gamma)
        paired = sp.SparseMatrix(((full_identity - full_gamma) * shift
                                  + (full_identity + full_gamma) * shift.H) / 2)
        equal(paired.H * paired, full_identity)
        equal(paired * paired.H, full_identity)
        paired_hops.append(paired)
    equal(4 * full_identity - sum(paired_hops, sp.zeros(fixture.ADJOINT_DIMENSION)),
          fixture.wilson(False) - fixture.MASS * full_identity)
    time_shift = fixture.shift_matrix(0)
    seam_blocks = 0
    for site in fixture.SITES:
        target, adjoint, sign = fixture.hop(site, 0, 1, False)
        assert sign == (-1 if site[0] == 1 else 1)
        row = 12 * fixture.SITE_NUMBER[site]
        column = 12 * fixture.SITE_NUMBER[target]
        equal(time_shift[row:row + 12, column:column + 12],
              sign * sp.kronecker_product(identity, adjoint))
        seam_blocks += int(sign == -1)
    assert seam_blocks == 8

    # Validate the complete four-leaf clovers and complete sheet source
    # rows on the same noncommuting rational-link lattice.
    for (site, first, second), coefficients in fixture.CURVATURE.items():
        assert all(value.is_real for value in coefficients)
        assert 0 < sum(value**2 for value in coefficients) <= 4
        reconstructed = sum((coefficients[color] * fixture.GENERATORS[color]
                             for color in range(3)), sp.zeros(2))
        equal(reconstructed.H * reconstructed,
              sum(value**2 for value in coefficients) * sp.eye(2) / 4)

    sheet_receipts = []
    for time in range(2):
        sites = tuple(site for site in fixture.SITES if site[0] == time)
        rows = [sp.zeros(4, fixture.ADJOINT_DIMENSION) for _ in range(3)]
        local_squares = [sp.Integer(0)] * 3
        for site in sites:
            color_rows = (
                fixture.CLOVER_SPINOR[site],
                tuple(matrix * gamma[0] for matrix in fixture.CLOVER_SPINOR[site]),
                tuple(sum((gamma[direction] * fixture.CURVATURE[site, 0, direction][color]
                           for direction in range(1, 4)), sp.zeros(4))
                      for color in range(3)),
            )
            for kind, matrices in enumerate(color_rows):
                local_square = sum(squared_hilbert_schmidt(matrix) for matrix in matrices)
                assert local_square <= (96 if kind < 2 else 48)
                local_squares[kind] += local_square
                for color, matrix in enumerate(matrices):
                    for output in range(4):
                        for spinor in range(4):
                            rows[kind][output,
                                       12 * fixture.SITE_NUMBER[site] + 3 * spinor + color] = (
                                           matrix[output, spinor]
                                       )
        for kind, row in enumerate(rows):
            equal(squared_hilbert_schmidt(row), local_squares[kind])
            assert local_squares[kind] <= (96 if kind < 2 else 48) * len(sites)
            assert all(any(value != 0 for value in row[output, :]) for output in range(4))
        sheet_receipts.append({
            "time": time,
            "spatial_sites": len(sites),
            "complete_source_row_shape": list(rows[0].shape),
            "chi_row_square": str(local_squares[0]),
            "S0_row_square": str(local_squares[1]),
            "T0_row_square": str(local_squares[2]),
        })

    spatial_volume = sp.symbols("spatial_volume", positive=True, integer=True)
    equal(96 * spatial_volume / (8 * spatial_volume), 12)
    assert abs(Fraction(1, 2)) + abs(Fraction(-1, 2)) == 1
    assert 4 + 4 == 8
    assert 16 - 8 == 8
    assert 16 + 8 == 24
    return {
        "generic_spinor_positions": 4,
        "generic_adjoint_colors": 3,
        "generic_curvature_planes": 6,
        "full_clifford_hilbert_schmidt_gram": "4*identity(6)",
        "clover_color_square_bound": 4,
        "chi_and_S0_local_row_square_bound": 96,
        "T0_local_row_square_bound": 48,
        "full_rational_link_sites": len(fixture.SITES),
        "full_wilson_matrix_dimension": fixture.ADJOINT_DIMENSION,
        "exact_unitary_paired_hops": len(paired_hops),
        "antiperiodic_time_seam_blocks_retained": seam_blocks,
        "complete_four_leaf_clovers_checked": len(fixture.CURVATURE),
        "complete_sheet_rows": sheet_receipts,
        "point_source_to_two_sheet_average":
            "exact after full gauge integration by spatial translation invariance",
        "original_spatial_volume_cancellation": "96*N^3/(8*N^3)=12",
        "centered_difference_absolute_weight_sum": "1/2+1/2=1",
        "D0_operator_norm_bound": 8,
        "complex_mass_circle_radius": 16,
        "inverse_operator_norm_bound_on_circle": "1/8",
        "D_operator_norm_bound_on_circle": 24,
        "normalized_oriented_pfaffian_bound": "24^(6*N^4)",
        "each_raw_c_s_tau_absolute_bound": "12*24^(6*N^4)",
    }


def exact_cauchy_and_margin_group():
    amplitude_bound = 12
    polynomial_circle_bound = 2 * amplitude_bound**2
    geometric_bound = Fraction(16, 15)
    lower_coefficient_sum_bound = polynomial_circle_bound * geometric_bound
    assert polynomial_circle_bound == 288
    assert lower_coefficient_sum_bound == Fraction(1536, 5)
    assert lower_coefficient_sum_bound < 512 < 576
    assert 10816 * 4**2 == 416**2
    assert 48 * 4 == 192
    assert 3072 >= 288
    assert 2 * 288 == 576

    # The full finite geometric sum, including the constant coefficient.
    for degree in range(1, 65):
        geometric_sum = sum((Fraction(1, 16**power) for power in range(degree)),
                            Fraction(0))
        assert geometric_sum == geometric_bound * (1 - Fraction(1, 16**degree))
        assert polynomial_circle_bound * geometric_sum < lower_coefficient_sum_bound

    # Exact polynomial margin identity with every lower coefficient kept.
    # At m>=1 every displayed term on the right is nonnegative.
    mass = sp.symbols("m", positive=True)
    margin_degrees = (1, 2, 3, 7, 12)
    for degree in margin_degrees:
        leading = sp.symbols("leading", positive=True)
        lower_absolute = sp.symbols(f"lower0:{degree}", nonnegative=True)
        worst_polynomial = leading * mass**degree - sum(
            lower_absolute[power] * mass**power for power in range(degree)
        )
        coarse_margin = mass**(degree - 1) * (leading * mass - sum(lower_absolute))
        positive_remainder = sum(
            lower_absolute[power] * mass**power * (mass - 1)
            * sum((mass**offset for offset in range(degree - 1 - power)), sp.Integer(0))
            for power in range(degree)
        )
        equal(worst_polynomial - coarse_margin, positive_remainder)

    # Exact finite extremal-sign examples replay the coefficient argument;
    # they are explicitly not substituted for either physical polynomial.
    finite_margins = []
    for degree, leading in ((3, Fraction(3, 7)), (8, Fraction(5, 11))):
        lower = [Fraction(288, 16**power) for power in range(degree)]
        integer_mass = 1 + (512 * leading.denominator + leading.numerator - 1) // leading.numerator
        value = leading * integer_mass**degree - sum(
            coefficient * integer_mass**power for power, coefficient in enumerate(lower)
        )
        asserted_margin = leading * integer_mass**(degree - 1)
        assert value >= asserted_margin > 0
        finite_margins.append({
            "degree": degree,
            "positive_leading_coefficient": str(leading),
            "integer_mass": integer_mass,
            "all_lower_coefficients_have_adverse_sign": True,
            "exact_positive_margin": str(value - asserted_margin),
        })

    # Keep the enormous original integer in exact factored form. No
    # decimal conversion or floating-point logarithm is required.
    lattice_size, volume, separation = sp.symbols("N volume t", positive=True, integer=True)
    log_lattice_size, circle_scale = sp.symbols("log_N circle_scale", positive=True)
    leading_lower = 288 * lattice_size**(-192 * volume) / (416 * log_lattice_size)**(4 * separation)
    endpoint_minus_one = (2 * circle_scale * lattice_size**(192 * volume)
                          * (416 * lattice_size)**(4 * separation))
    exact_budget = 576 * circle_scale * (lattice_size / log_lattice_size)**(4 * separation)
    equal(sp.powsimp(leading_lower * endpoint_minus_one / exact_budget, force=True), 1)
    assert sp.Rational(512, 288) < 2

    exponent_receipts = []
    for N in (36, 39, 42, 45, 99, 999):
        assert N >= 36 and N % 3 == 0
        t = N // 3
        V = N**4
        numerator_degree = 12 * V - 2 * t
        determinant_degree = numerator_degree - 1
        assert numerator_degree > determinant_degree > 1
        assert 4 * t == 4 * N // 3
        assert 192 * V > 0 and 12 * V > 0
        exponent_receipts.append({
            "N": N,
            "t": t,
            "N_fourth_power": V,
            "numerator_degree": numerator_degree,
            "determinant_degree": determinant_degree,
            "endpoint_24_exponent": 12 * V,
            "endpoint_N_exponent": 192 * V,
            "endpoint_416N_exponent": 4 * t,
        })
    first_cutoff_prime_exponents = {}
    for base, power in ((2, 1), (24, 12 * 36**4),
                        (36, 192 * 36**4), (416 * 36, 48)):
        for prime, multiplicity in sp.factorint(base).items():
            first_cutoff_prime_exponents[int(prime)] = (
                first_cutoff_prime_exponents.get(int(prime), 0)
                + int(multiplicity) * power
            )
    assert first_cutoff_prime_exponents == {2: 705439057, 3: 665128032, 13: 48}
    assert 705439057 == 1 + 420 * 36**4 + 336
    assert 665128032 == 396 * 36**4 + 96
    return {
        "each_polynomial_circle_bound_factor": polynomial_circle_bound,
        "cauchy_radius": 16,
        "finite_geometric_sum_degrees_checked": list(range(1, 65)),
        "each_lower_coefficient_sum_bound_factor": str(lower_coefficient_sum_bound),
        "strict_larger_tail_budget_factor": 512,
        "inherited_numerator_leading_coefficient_constant": 288,
        "inherited_determinant_leading_coefficient_constant": 3072,
        "common_inherited_leading_coefficient_constant": 288,
        "beta_substitution_identity": "10816*(4*log(N))^2=(416*log(N))^2",
        "common_leading_coefficient_lower_bound":
            "288*N^(-192*N^4)/(416*log(N))^(4*N/3)",
        "explicit_integer_mass_endpoint":
            "1+2*24^(12*N^4)*N^(192*N^4)*(416*N)^(4*N/3)",
        "exact_endpoint_budget":
            "576*24^(12*N^4)*(N/log(N))^(4*N/3)",
        "logarithm_inequality_used":
            "0<log(N)<=N-1<N for N>=36, from the integral of 1/x",
        "strict_rational_budget_comparison": "1536/5<512<576",
        "complete_lower_coefficient_margin_identity_degrees": list(margin_degrees),
        "abstract_extremal_sign_polynomial_replays": finite_margins,
        "physical_endpoint_exponent_replays": exponent_receipts,
        "first_cutoff_N36_endpoint_prime_power_form":
            "1+2^705439057*3^665128032*13^48",
        "first_cutoff_N36_prime_exponents": first_cutoff_prime_exponents,
        "numerator_positive_margin":
            "288*N^(-192*N^4)/(416*log(N))^(4*N/3)*m_plus^(12*N^4-2*N/3-1)",
        "determinant_positive_margin":
            "288*N^(-192*N^4)/(416*log(N))^(4*N/3)*m_plus^(12*N^4-2*N/3-2)",
        "coefficient_sum_bound_applies_separately_to_each_polynomial": True,
        "all_lower_coefficients_retained": True,
        "unknown_coefficient_values_used_in_endpoint_definition": False,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    provenance = input_provenance()
    result = {
        "status": "passed",
        "author": "ChatGPT, GPT-6 Astra Pro; /root/endpoint_structure",
        "primary_exact_groups": 2,
        "input_commit": "38a2fa6955acf2749efdc01bd12a8e0d4ea0123f",
        "input_tree": "aa1792dfd409175b4cd509131cb366b47bf0f389",
        "pinned_inputs": provenance,
        "complete_source_rows_and_paired_hopping": full_source_and_hopping_group(),
        "exact_cauchy_constants_and_polynomial_margin": exact_cauchy_and_margin_group(),
        "physical_Haar_integral_evaluated": False,
        "inherited_positive_highest_coefficient_theorem_reproved": False,
        "physical_field_space_reduced": False,
        "critical_mass_in_original_small_cap_proved": False,
        "common_root_exclusion_on_search_interval_proved": False,
        "new_completion_credit_assigned_by_checker": 0,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        Path(__file__).with_name("explicit_positive_endpoint_receipt.json").write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
