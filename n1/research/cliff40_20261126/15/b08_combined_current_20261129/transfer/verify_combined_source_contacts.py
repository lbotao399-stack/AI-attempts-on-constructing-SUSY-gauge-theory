#!/usr/bin/env python3
"""Exact source/contact algebra; no original lattice integral or inequality."""

from pathlib import Path
import json
import platform
import sympy as sp


HERE = Path(__file__).resolve().parent
I = sp.I
PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
GENERATORS = [-I * value / 2 for value in PAULI]


def sparse(value):
    return sp.SparseMatrix(value)


def commutator(first, second):
    return first * second - second * first


def matrix_zero(value):
    for entry in value.todok().values():
        assert sp.cancel(entry) == 0


def nonzero(value):
    return any(sp.cancel(entry) != 0 for entry in value.todok().values())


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


def full_density_fixture(rows):
    halves, inverses = [], []
    for point in range(3):
        weights = [sp.Rational(mode + point + 3, mode + 2)
                   for mode in range(6)]
        diagonal = sparse(sp.diag(*[
            sp.prod(weights[mode] for mode in range(6)
                    if occupation & (1 << mode))
            for occupation in range(64)]))
        diagonal_inverse = sparse(sp.diag(*[
            1 / diagonal[occupation, occupation]
            for occupation in range(64)]))
        pair = (rows[0] * rows[1] / 3 if point == 1 else
                rows[4] * rows[5] / 5 if point == 2 else sp.zeros(64))
        triangular = sparse(sp.eye(64) + pair)
        triangular_inverse = sparse(sp.eye(64) - pair)
        half = sparse(triangular * diagonal * triangular.adjoint())
        inverse = sparse(triangular_inverse.adjoint() * diagonal_inverse
                         * triangular_inverse)
        matrix_zero(sparse(half * inverse - sp.eye(64)))
        matrix_zero(sparse(half - half.adjoint()))
        halves.append(half)
        inverses.append(inverse)
    return halves, inverses


def link_values():
    outgoing = [sp.eye(2), I * PAULI[0], I * PAULI[1]]
    incoming = [I * PAULI[2], sp.eye(2),
                (sp.eye(2) + I * PAULI[0] + I * PAULI[1]
                 + I * PAULI[2]) / 2]
    for value in outgoing + incoming:
        assert sp.simplify(value.det()) == 1
        matrix_zero(sparse(value * value.adjoint() - sp.eye(2)))
    return outgoing, [value.adjoint() for value in incoming]


def check_full_occupation_contact_identity():
    rows = canonical_rows()
    for first in range(6):
        for second in range(6):
            matrix_zero(sparse(rows[first] * rows[second]
                               + rows[second] * rows[first]))
            matrix_zero(sparse(rows[first] * rows[second].adjoint()
                               + rows[second].adjoint() * rows[first]
                               - (sp.eye(64) if first == second else sp.zeros(64))))
    halves, inverses = full_density_fixture(rows)
    density = [sparse(half * half) for half in halves]
    kinetic = sp.Matrix([[4, 1, 1], [1, 4, 1], [1, 1, 4]])
    assert kinetic.eigenvals() == {6: 1, 3: 2}
    transfer = [[sparse(halves[left] * kinetic[left, right] * halves[right])
                 for right in range(3)] for left in range(3)]
    comparisons = 0
    nonzero_contacts = {"annihilator": 0, "creator": 0}
    wrong_color_detected = False
    for row in rows:
        boundary = [sparse(halves[p] * row * inverses[p]) for p in range(3)]
        for point in range(3):
            true_central = sparse(inverses[point] * row * halves[point])
            matrix_zero(sparse(true_central - boundary[point]
                - inverses[point] * commutator(row, density[point]) * inverses[point]))
            matrix_zero(sparse(true_central.adjoint() - boundary[point].adjoint()
                - inverses[point] * commutator(density[point], row.adjoint())
                * inverses[point]))
            comparisons += 2
        for left in range(3):
            for right in range(3):
                actual = sparse(boundary[left] * transfer[left][right]
                                - transfer[left][right] * boundary[right])
                expected = sparse(halves[left] * kinetic[left, right]
                                  * commutator(row, density[right]) * inverses[right])
                matrix_zero(sparse(actual - expected))
                actual_creator = sparse(transfer[left][right]
                                        * boundary[right].adjoint()
                                        - boundary[left].adjoint()
                                        * transfer[left][right])
                expected_creator = sparse(inverses[left]
                    * commutator(density[left], row.adjoint())
                    * kinetic[left, right] * halves[right])
                matrix_zero(sparse(actual_creator - expected_creator))
                comparisons += 2

        # Full color contractions at different boundary configurations. All
        # three middle gauge configurations and all 64 occupations are kept.
        for links in link_values():
            for generator in GENERATORS:
                original_ann = sparse(sp.zeros(64))
                central_ann = sparse(sp.zeros(64))
                contact_ann = sparse(sp.zeros(64))
                original_cre = sparse(sp.zeros(64))
                central_cre = sparse(sp.zeros(64))
                contact_cre = sparse(sp.zeros(64))
                wrong_color_ann = sparse(sp.zeros(64))
                for middle in range(3):
                    first_color = links[0] - links[middle]
                    last_color = links[1].adjoint() - links[middle].adjoint()
                    coefficient = sp.trace(generator * first_color * last_color)
                    wrong_coefficient = sp.trace(first_color * generator * last_color)
                    weight = kinetic[0, middle] * kinetic[middle, 1]
                    original_ann += coefficient * weight * (
                        halves[0] * row * density[middle] * halves[1])
                    central_ann += coefficient * weight * (
                        halves[0] * density[middle] * row * halves[1])
                    contact_ann += coefficient * weight * (
                        halves[0] * commutator(row, density[middle]) * halves[1])
                    original_cre += coefficient * weight * (
                        halves[0] * density[middle] * row.adjoint() * halves[1])
                    central_cre += coefficient * weight * (
                        halves[0] * row.adjoint() * density[middle] * halves[1])
                    contact_cre += coefficient * weight * (
                        halves[0] * commutator(density[middle], row.adjoint()) * halves[1])
                    wrong_color_ann += wrong_coefficient * weight * (
                        halves[0] * row * density[middle] * halves[1])
                matrix_zero(sparse(original_ann - central_ann - contact_ann))
                matrix_zero(sparse(original_cre - central_cre - contact_cre))
                nonzero_contacts["annihilator"] += int(nonzero(contact_ann))
                nonzero_contacts["creator"] += int(nonzero(contact_cre))
                wrong_color_detected |= nonzero(sparse(original_ann - wrong_color_ann))
                comparisons += 2
    assert nonzero_contacts["annihilator"] > 0
    assert nonzero_contacts["creator"] > 0
    assert wrong_color_detected
    return {"name": "complete_occupation_source_contacts",
            "passed": True,
            "details": {"canonical_modes": 6, "occupations_retained": 64,
                        "gauge_fixture_points": 3,
                        "exact_operator_comparisons": comparisons,
                        "density_contacts_nonzero": nonzero_contacts,
                        "dropping_density_contacts_rejected": True,
                        "moving_color_generator_through_link_rejected": True,
                        "positive_gaussian_density_by_explicit_congruence": True,
                        "fixture_is_not_the_original_Haar_integral": True}}


def color_trace(value, generator, dimension):
    return sparse(sp.Matrix(dimension, dimension, lambda row, column:
        sum(generator[first, second] * value[2 * row + second, 2 * column + first]
            for first in range(2) for second in range(2))))


def check_original_cut_combination():
    # The active mode is tensored with all 32 spectator occupations. The
    # six-dimensional matrices below represent the exact active factor;
    # multiplying each trace by 32 performs the complete 64-state Fock sum.
    row = sparse(sp.kronecker_product(sp.eye(3), sp.Matrix([[0, 1], [0, 0]])))
    half = sparse(sp.diag(1, 2, 2, 3, 3, 5))
    inverse = sparse(half.inv())
    density = sparse(half * half)
    kinetic = sparse(sp.kronecker_product(
        sp.Matrix([[4, 1, 1], [1, 4, 1], [1, 1, 4]]), sp.eye(2)))
    transfer = sparse(half * kinetic * half)
    boundary = sparse(half * row * inverse)
    transfer_color = sparse(sp.kronecker_product(transfer, sp.eye(2)))
    boundary_color = sparse(sp.kronecker_product(boundary, sp.eye(2)))
    source_contact = sparse(sp.kronecker_product(
        half * kinetic * commutator(row, density) * inverse, sp.eye(2)))
    magnetic = sparse(half * kinetic
        * sp.kronecker_product(sp.diag(1, 2, 4), sp.eye(2))
        * row * density * kinetic * half)
    ordered = {"annihilator": sparse(sp.zeros(6)),
               "creator": sparse(sp.zeros(6))}
    centered = {name: sparse(sp.zeros(6)) for name in ordered}
    contacts = {name: sparse(sp.zeros(6)) for name in ordered}
    true_central = {name: sparse(sp.zeros(6)) for name in ordered}
    central_source_color = sparse(sp.kronecker_product(
        inverse * row * half, sp.eye(2)))
    electric = sparse(sp.zeros(6))
    for orientation, links in enumerate(link_values()):
        link = sparse(sp.diag(*[sp.kronecker_product(sp.eye(2), value)
                                for value in links]))
        left = sparse(commutator(link, transfer_color))
        right = sparse(commutator(transfer_color, link.adjoint()))
        sign = 1 if orientation == 0 else -1
        generator = GENERATORS[2]
        ordered["annihilator"] += sign * color_trace(
            boundary_color * left * right, generator, 6)
        ordered["creator"] += sign * color_trace(
            left * right * boundary_color.adjoint(), generator, 6)
        centered["annihilator"] += sign * color_trace(
            left * boundary_color * right, generator, 6)
        centered["creator"] += sign * color_trace(
            left * boundary_color.adjoint() * right, generator, 6)
        true_central["annihilator"] += sign * color_trace(
            left * central_source_color * right, generator, 6)
        true_central["creator"] += sign * color_trace(
            left * central_source_color.adjoint() * right, generator, 6)
        contacts["annihilator"] += sign * color_trace(
            commutator(link, source_contact) * right, generator, 6)
        contacts["creator"] += sign * color_trace(
            left * commutator(source_contact.adjoint(), link.adjoint()), generator, 6)
        defect = sparse(link * transfer_color * link.adjoint() - transfer_color)
        electric += sign * color_trace(boundary_color
            * (transfer_color * defect + defect * transfer_color), generator, 6) / 2
    for name in ordered:
        matrix_zero(sparse(ordered[name] - centered[name] - contacts[name]))
        matrix_zero(sparse(ordered[name] - true_central[name]))
        assert nonzero(contacts[name])
    assert nonzero(electric)
    assert nonzero(magnetic)
    alpha = sp.Symbol("alpha", real=True)
    arc_checks = 0
    wrong_arc_detected = False
    interference_nonzero = False
    for period in (36, 39):
        separation = period // 3
        left_arc = transfer ** (separation - 2)
        right_arc = transfer ** (period - separation - 2)

        def thermal(first, second, first_arc=left_arc, second_arc=right_arc):
            return sp.expand(32 * sp.trace(first.adjoint() * first_arc * second * second_arc))

        for name in ordered:
            electric_order = electric if name == "annihilator" else -electric.adjoint()
            magnetic_order = magnetic if name == "annihilator" else -magnetic.adjoint()
            current = sparse(electric_order + magnetic_order)
            interference = sp.expand(
                thermal(electric_order, magnetic_order)
                + thermal(magnetic_order, electric_order))
            assert interference != 0
            interference_nonzero = True
            denominator = thermal(current, current)
            assert sp.im(denominator) == 0 and denominator > 0
            original = alpha * magnetic_order - ordered[name] / 2
            reduced = alpha * magnetic_order - (centered[name] + contacts[name]) / 2
            direct_pair = (thermal(current, original) + thermal(original, current)) / 2
            reduced_pair = (thermal(current, reduced) + thermal(reduced, current)) / 2
            assert sp.expand(direct_pair - reduced_pair) == 0
            # Preserve both orders, even though this fixture's annihilator
            # and creator coefficients belong to distinct spinor entries.
            omitted = alpha * magnetic_order - centered[name] / 2
            omission_error = sp.expand(direct_pair - (
                thermal(current, omitted) + thermal(omitted, current)) / 2)
            assert omission_error != 0
            shifted = (thermal(current, original,
                transfer ** (separation - 1),
                transfer ** (period - separation - 3))
                + thermal(original, current,
                transfer ** (separation - 1),
                transfer ** (period - separation - 3))) / 2
            wrong_arc_detected |= sp.expand(direct_pair - shifted) != 0
            arc_checks += 1
    assert interference_nonzero
    assert wrong_arc_detected
    return {"name": "original_cut_combined_pairing",
            "passed": True,
            "details": {"periods": [36, 39],
                        "integer_arc_pairs": [[10, 22], [11, 24]],
                        "exact_pairing_comparisons": arc_checks,
                        "thermal_source_placements": "both with one-half average",
                        "occupations_retained": 64,
                        "both_bond_orientations_retained": True,
                        "electric_magnetic_interference_nonzero": True,
                        "dropping_density_contact_changes_signed_pairing": True,
                        "shifting_original_cut_rejected": True,
                        "no_physical_or_current_relative_bound_claimed": True}}


def main():
    groups = [check_full_occupation_contact_identity(),
              check_original_cut_combination()]
    receipt = {"python": platform.python_version(),
               "sympy": sp.__version__,
               "passed": all(group["passed"] for group in groups),
               "exact_check_groups": len(groups),
               "groups": groups,
               "original_interacting_integral_executed": False,
               "current_relative_estimate_proved": False}
    (HERE / "combined_source_contacts_checks.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
