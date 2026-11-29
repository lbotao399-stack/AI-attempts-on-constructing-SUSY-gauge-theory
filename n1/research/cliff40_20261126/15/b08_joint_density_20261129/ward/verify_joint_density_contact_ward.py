#!/usr/bin/env python3
"""Exact Gaussian and thermal source audits; no physical relative bound."""

from pathlib import Path
import json
import platform
import sympy as sp


HERE = Path(__file__).resolve().parent
PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
EPSILON = sp.Matrix([[0, 1], [-1, 0]])
GAMMA0 = sp.diag(1, 1, -1, -1)
GAMMA = [sp.BlockMatrix([[sp.zeros(2), sp.I * value],
                        [-sp.I * value, sp.zeros(2)]]).as_explicit()
         for value in PAULI]


def canonical(value):
    return sp.SparseMatrix(value).applyfunc(sp.expand)


def zero(value):
    assert all(sp.cancel(entry) == 0 for entry in
               sp.SparseMatrix(value).todok().values())


def is_nonzero(value):
    return any(sp.cancel(entry) != 0 for entry in
               sp.SparseMatrix(value).todok().values())


def canonical_rows():
    rows = []
    for mode in range(6):
        entries = {}
        for occupation in range(64):
            if occupation & (1 << mode):
                entries[(occupation ^ (1 << mode), occupation)] = (
                    -1) ** ((occupation & ((1 << mode) - 1)).bit_count())
        rows.append(sp.SparseMatrix(64, 64, entries))
    return rows


def adjoint_links():
    links = [(3 * sp.eye(2) + 4 * sp.I * PAULI[0]) / 5,
             (5 * sp.eye(2) + 12 * sp.I * PAULI[1]) / 13,
             (8 * sp.eye(2) + 15 * sp.I * PAULI[2]) / 17]
    result = []
    for link in links:
        zero(link * link.adjoint() - sp.eye(2))
        assert sp.expand(link.det()) == 1
        value = canonical(sp.Matrix(3, 3, lambda row, col:
            sp.trace(PAULI[row] * link * PAULI[col] * link.adjoint()) / 2))
        zero(value * value.T - sp.eye(3))
        assert value.det() == 1
        result.append(value)
    assert is_nonzero(result[0] * result[1] - result[1] * result[0])
    return result


def full_gaussian_density(rows, matrix_b, matrix_a):
    pair = sp.SparseMatrix(64, 64, {})
    for first in range(6):
        for second in range(first + 1, 6):
            pair -= matrix_a[first, second] * rows[first] * rows[second]
    pair = canonical(pair)
    pair2 = canonical(pair * pair)
    pair3 = canonical(pair2 * pair)
    zero(pair3 * pair)
    triangular = canonical(sp.eye(64) + pair + pair2 / 2 + pair3 / 6)
    inverse = canonical(sp.eye(64) - pair + pair2 / 2 - pair3 / 6)
    zero(triangular * inverse - sp.eye(64))
    diagonal_entries = [sp.prod(matrix_b[mode, mode] for mode in range(6)
                               if not occupation & (1 << mode))
                        for occupation in range(64)]
    assert all(entry > 0 for entry in diagonal_entries)
    diagonal = sp.SparseMatrix(sp.diag(*diagonal_entries))
    density = canonical(triangular * diagonal * triangular.adjoint())
    zero(density - density.adjoint())
    return density


def check_joint_inverse_free_gaussian_ward():
    rows = canonical_rows()
    for first in range(6):
        for second in range(6):
            zero(rows[first] * rows[second] + rows[second] * rows[first])
            zero(rows[first] * rows[second].T + rows[second].T * rows[first]
                 - (sp.eye(64) if first == second else sp.zeros(64)))
    links = adjoint_links()
    matrix_a = canonical(sum((sp.I * sp.kronecker_product(
        EPSILON * PAULI[direction], links[direction] - links[direction].T) / 2
        for direction in range(3)), sp.zeros(6)))
    zero(matrix_a.T + matrix_a)
    assert is_nonzero(matrix_a)
    for first in range(4):
        for second in range(4):
            gammas = [GAMMA0] + GAMMA
            zero(gammas[first] * gammas[second]
                 + gammas[second] * gammas[first]
                 - (2 * sp.eye(4) if first == second else sp.zeros(4)))
    gaussian_rows_checked = 0
    density_contacts_checked = 0
    dictionary_checks = 0
    nonzero_contact_rows = 0
    omitted_pairing_detected = False
    wrong_dirac_sign_detected = False
    for mass in (sp.Rational(-1, 2592), sp.Rational(1, 2592)):
        color_b = canonical((mass + 4) * sp.eye(3)
                            - sum((link + link.T for link in links),
                                  sp.zeros(3)) / 2)
        assert color_b.is_diagonal()
        matrix_b = canonical(sp.kronecker_product(sp.eye(2), color_b))
        density = full_gaussian_density(rows, matrix_b, matrix_a)
        left_sources = [canonical(row * density) for row in rows]
        right_sources = [canonical(density * row.T) for row in rows]
        for first in range(6):
            b_annihilator = canonical(sum((matrix_b[first, second]
                * left_sources[second] for second in range(6)), sp.zeros(64)))
            a_creator = canonical(sum((matrix_a.adjoint()[first, second]
                * right_sources[second] for second in range(6)), sp.zeros(64)))
            b_creator = canonical(sum((matrix_b.T[first, second]
                * right_sources[second] for second in range(6)), sp.zeros(64)))
            a_annihilator = canonical(sum((matrix_a[first, second]
                * left_sources[second] for second in range(6)), sp.zeros(64)))
            zero(density * rows[first] - b_annihilator - a_creator)
            zero(rows[first].T * density - b_creator + a_annihilator)
            gaussian_rows_checked += 2
            annihilator_contact = canonical(rows[first] * density
                                            - density * rows[first])
            creator_contact = canonical(density * rows[first].T
                                        - rows[first].T * density)
            zero(annihilator_contact + b_annihilator
                 - left_sources[first] + a_creator)
            zero(creator_contact - a_annihilator
                 + b_creator - right_sources[first])
            density_contacts_checked += 2
            nonzero_contact_rows += int(is_nonzero(annihilator_contact))
            nonzero_contact_rows += int(is_nonzero(creator_contact))
            omitted_pairing_detected |= is_nonzero(a_creator)
            omitted_pairing_detected |= is_nonzero(a_annihilator)
        # Full coherent dictionary, compared as a 12-by-12 coefficient identity.
        contact = sp.BlockMatrix([
            [sp.eye(6) - matrix_b, -matrix_a.adjoint()],
            [matrix_a, sp.eye(6) - matrix_b.T]]).as_explicit()
        dictionary = sp.BlockMatrix([
            [sp.zeros(6), sp.kronecker_product(EPSILON, sp.eye(3))],
            [sp.eye(6), sp.zeros(6)]]).as_explicit()
        derivative = canonical(sum((sp.kronecker_product(
            GAMMA[direction], links[direction] - links[direction].T) / 2
            for direction in range(3)), sp.zeros(12)))
        spatial = canonical(sp.kronecker_product(sp.eye(4),
                                                color_b - sp.eye(3))
                            + derivative)
        zero(dictionary * contact + spatial * dictionary)
        # Boundary source = complete source minus the entire contact source.
        zero(dictionary * (sp.eye(12) - contact)
             - (sp.eye(12) + spatial) * dictionary)
        dictionary_checks += 2
        wrong_dirac_sign_detected |= is_nonzero(dictionary * contact
            + (spatial - 2 * derivative) * dictionary)
    assert nonzero_contact_rows == density_contacts_checked
    assert omitted_pairing_detected and wrong_dirac_sign_detected
    return {
        "name": "joint_inverse_free_gaussian_density_ward",
        "passed": True,
        "details": {
            "canonical_modes": 6,
            "occupations_retained": 64,
            "masses": ["-1/2592", "1/2592"],
            "original_B_and_pairing_A_matrix_forms": True,
            "noncommuting_exact_SU2_adjoint_links": True,
            "gaussian_source_rows_checked": gaussian_rows_checked,
            "density_contact_rows_checked": density_contacts_checked,
            "nonzero_density_contact_rows": nonzero_contact_rows,
            "whole_spinor_and_boundary_recombination_checks": dictionary_checks,
            "omitted_pairing_detected": omitted_pairing_detected,
            "wrong_spatial_Dirac_sign_detected": wrong_dirac_sign_detected,
            "physical_spinor_components_not_truncated": True,
            "finite_fixture_is_not_original_lattice_integral": True
        }
    }


def antiperiodic_inverse(period, weight):
    shift = sp.SparseMatrix(period, period,
        {(row, (row + 1) % period): (-1 if row == period - 1 else 1)
         for row in range(period)})
    inverse = sp.Matrix(period, period, lambda row, col:
        (-1) ** ((row + ((col - row) % period)) // period)
        * weight ** (period - 1 - ((col - row) % period))
        / (weight ** period + 1))
    zero(shift ** period + sp.eye(period))
    zero((weight * sp.eye(period) - shift) * inverse - sp.eye(period))
    zero((weight * sp.eye(period) - shift.T) * inverse.T - sp.eye(period))
    return shift, inverse


def check_original_thermal_support_and_orders():
    comparisons = 0
    separated_ward_checks = 0
    seam_checks = 0
    coincident_contact_checks = 0
    wrong_source_sign_detected = False
    wrong_seam_detected = False
    for period in (36, 39):
        for mass in (sp.Rational(-1, 2592), sp.Rational(1, 2592)):
            # Flat spatial links give exactly B_m=(1+m)I, A_can=0.
            weight = 1 + mass
            shift, inverse = antiperiodic_inverse(period, weight)
            seam_checks += 1
            partition = sum(weight ** ((6 - occupation.bit_count()) * period)
                            for occupation in range(64))
            assert sp.cancel(partition - (weight ** period + 1) ** 6) == 0
            for separation in (period // 3, 2 * period // 3):
                assert separation != 0
                for mode in range(6):
                    # Exact ordinary Fock traces, summed over all 64 states.
                    # The two signs are the inherited ordered coherent map.
                    first = -sum(weight ** ((6 - occupation.bit_count())
                        * period + separation)
                        for occupation in range(64) if occupation & (1 << mode))
                    second = -sum(weight ** ((6 - occupation.bit_count())
                        * period - separation)
                        for occupation in range(64)
                        if not occupation & (1 << mode))
                    first = sp.cancel(first / (weight * partition))
                    second = sp.cancel(second / (weight * partition))
                    assert first == inverse[separation, 0]
                    assert second == -inverse[0, separation]
                    comparisons += 2
                    wrong_source_sign_detected |= first != -inverse[separation, 0]
                    assert sp.cancel(weight * inverse[separation, 0]
                        - inverse[separation + 1, 0]) == 0
                    assert sp.cancel(-weight * inverse[0, separation]
                        + inverse[0, separation - 1]) == 0
                    separated_ward_checks += 2
                    # Contact = minus spatial stencil, with actual neighbors.
                    assert sp.cancel(-(weight - 1) * first
                        - (first - inverse[separation + 1, 0])) == 0
                    assert sp.cancel(-(weight - 1) * second
                        - (second + inverse[0, separation - 1])) == 0
                    separated_ward_checks += 2
            assert sp.cancel(weight * inverse[0, 0] - inverse[1, 0]) == 1
            assert sp.cancel(-weight * inverse[0, 0] + inverse[0, period - 1]
                             * (-1)) == -1
            coincident_contact_checks += 2
            # Changing the seam while retaining the original inverse must fail.
            periodic_shift = sp.Matrix(shift)
            periodic_shift[period - 1, 0] = 1
            wrong_seam_detected |= is_nonzero(
                (weight * sp.eye(period) - periodic_shift) * inverse
                - sp.eye(period))
    assert wrong_source_sign_detected and wrong_seam_detected
    return {
        "name": "original_thermal_seam_and_separated_density_ward",
        "passed": True,
        "details": {
            "periods": [36, 39],
            "source_slices": [[12, 24], [13, 26]],
            "canonical_modes": 6,
            "occupations_retained": 64,
            "masses": ["-1/2592", "1/2592"],
            "exact_Fock_to_coherent_order_comparisons": comparisons,
            "separated_Ward_and_actual_temporal_neighbor_checks": separated_ward_checks,
            "antiperiodic_seam_checks": seam_checks,
            "coincident_contact_checks": coincident_contact_checks,
            "both_Majorana_coherent_orders": True,
            "both_original_source_placements": True,
            "wrong_source_sign_detected": wrong_source_sign_detected,
            "wrong_temporal_seam_detected": wrong_seam_detected,
            "finite_fixture_spatial_links": "one site, flat spatial links",
            "gauge_integral_or_interacting_current_estimate": False,
            "no_shift_of_linked_coefficient_or_exterior_arc": True
        }
    }


def main():
    assert sp.__version__ == "1.14.0"
    groups = [check_joint_inverse_free_gaussian_ward(),
              check_original_thermal_support_and_orders()]
    receipt = {
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "passed": all(group["passed"] for group in groups),
        "exact_check_groups": len(groups),
        "groups": groups,
        "original_interacting_integral_executed": False,
        "whole_linked_remainder_bound_proved": False,
        "current_relative_estimate_proved": False,
        "score_or_criteria_changed": False
    }
    (HERE / "joint_density_contact_ward_checks.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"exact_check_groups": len(groups), "passed": True,
                      "current_relative_estimate_proved": False}))


if __name__ == "__main__":
    main()
