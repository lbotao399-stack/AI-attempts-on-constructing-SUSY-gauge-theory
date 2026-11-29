#!/usr/bin/env python3
"""Exact checks of the complete temporal-winding calculation.

The finite fixture is the entire 3 x 1 x 1 x 1 Wilson matrix with all
36 Majorana positions. It is a method check, not the original N^4
integral, a physical center, a determinant certificate or a tuned family.
No floating point evaluation or omitted fermion mode is used.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I

ROOT = Path(__file__).resolve().parent


def equal(left, right):
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        difference = left - right
        if any(sp.cancel(value) != 0 for value in difference):
            raise AssertionError("nonzero complete matrix difference")
    elif sp.cancel(left - right) != 0:
        raise AssertionError(sp.cancel(left - right))


def exact_product(*matrices):
    """Multiply fixed finite matrices in the exact Gaussian rational field."""
    value = matrices[0].to_DM().convert_to(QQ_I)
    for matrix in matrices[1:]:
        value = value.matmul(matrix.to_DM().convert_to(QQ_I))
    return value.to_Matrix()


def source_pins():
    data = json.loads((ROOT / "source_registry.json").read_text())
    assert data["input_commit"] == "c8b274878f901690f7f3a9e6861bcdaba3c1fdf3"
    assert data["input_tree"] == "352b70b2cac5afa684992af3afd65d48dc84ab47"
    assert len(data["sources"]) == 5
    for source in data["sources"]:
        value = (ROOT / source["local_path"]).read_bytes()
        assert len(value) == source["bytes"]
        assert hashlib.sha256(value).hexdigest() == source["sha256"]
        assert hashlib.sha1(b"blob " + str(len(value)).encode()
                            + b"\0" + value).hexdigest() == source["git_blob"]
    return len(data["sources"])


def pfaffian(matrix):
    """Exact skew Gaussian elimination, retaining the entire matrix."""
    equal(matrix.T, -matrix)
    value = QQ_I.one
    work = matrix.to_DM().convert_to(QQ_I).to_list()
    dimension = matrix.rows
    for position in range(0, dimension, 2):
        pivot = next((other for other in range(position + 1, dimension)
                      if work[position][other] != QQ_I.zero), None)
        if pivot is None:
            return sp.S.Zero
        if pivot != position + 1:
            work[pivot], work[position + 1] = work[position + 1], work[pivot]
            for row in work:
                row[pivot], row[position + 1] = row[position + 1], row[pivot]
            value = -value
        pivot_value = work[position][position + 1]
        value *= pivot_value
        for first in range(position + 2, dimension):
            for second in range(first + 1, dimension):
                work[first][second] += (
                    work[position][second] * work[position + 1][first]
                    - work[position][first] * work[position + 1][second]) / pivot_value
                work[second][first] = -work[first][second]
    return QQ_I.to_sympy(value)


def full_matrix_fixture():
    identity2 = sp.eye(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.kronecker_product(pauli[0], identity2)] + [
        sp.kronecker_product(pauli[1], item) for item in pauli]
    charge = sp.kronecker_product(pauli[2], sp.Matrix([[0, 1], [-1, 0]]))
    for first in range(4):
        equal(gamma[first].H, gamma[first])
        equal(charge * gamma[first] * charge.inv(), -gamma[first].T)
        for second in range(4):
            equal(gamma[first] * gamma[second] + gamma[second] * gamma[first],
                  2 * sp.eye(4) if first == second else sp.zeros(4))
    equal(charge.H * charge, sp.eye(4))

    # Adjoint rotations of actual SU(2) quarter-turn elements. They are
    # orthogonal, determinant one, and do not commute with one another.
    rotation = [sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
                sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    for item in rotation:
        equal(item.T * item, sp.eye(3))
        equal(item.det(), 1)
    assert rotation[0] * rotation[1] != rotation[1] * rotation[0]
    period, slice_dimension = 3, 12
    mass = sp.Rational(1, 2)
    spatial_blocks, spatial_positive = [], []
    for time in range(period):
        block = (mass + 4) * sp.eye(slice_dimension)
        positive = sp.zeros(slice_dimension)
        for direction in range(3):
            shift = sp.kronecker_product(sp.eye(4), rotation[(direction + time) % 3])
            spin = sp.kronecker_product(gamma[direction + 1], sp.eye(3))
            block -= ((sp.eye(slice_dimension) - spin) * shift
                      + (sp.eye(slice_dimension) + spin) * shift.H) / 2
            positive += (shift - sp.eye(slice_dimension)).H * (
                shift - sp.eye(slice_dimension)) / 2
        equal((block + block.H) / 2, (1 + mass) * sp.eye(slice_dimension) + positive)
        spatial_blocks.append(block)
        spatial_positive.append(positive)
    spatial = sp.diag(*spatial_blocks)
    inverse_spatial = sp.diag(*(block.inv(method="DM") for block in spatial_blocks))
    equal(inverse_spatial * spatial, sp.eye(period * slice_dimension))
    temporal_gamma = sp.kronecker_product(sp.eye(period), gamma[0], sp.eye(3))
    full_charge = sp.kronecker_product(sp.eye(period), charge, sp.eye(3))
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    full_gamma5 = sp.kronecker_product(sp.eye(period), gamma5, sp.eye(3))
    systems = {}
    for seam_sign in (1, -1):
        forward = sp.zeros(period * slice_dimension)
        for time in range(period):
            next_time = (time + 1) % period
            holonomy = rotation[0] if time == period - 1 else sp.eye(3)
            factor = seam_sign if time == period - 1 else 1
            forward[time * slice_dimension:(time + 1) * slice_dimension,
                    next_time * slice_dimension:(next_time + 1) * slice_dimension] = (
                        factor * sp.kronecker_product(sp.eye(4), holonomy))
        equal(forward.H * forward, sp.eye(period * slice_dimension))
        hopping = ((sp.eye(period * slice_dimension) - temporal_gamma) * forward
                   + (sp.eye(period * slice_dimension) + temporal_gamma) * forward.H) / 2
        equal(hopping.H * hopping, sp.eye(period * slice_dimension))
        wilson = spatial - hopping
        equal(full_gamma5 * wilson * full_gamma5, wilson.H)
        equal((full_charge * wilson).T, -full_charge * wilson)
        systems[seam_sign] = {"hopping": hopping, "wilson": wilson,
                              "temporal_product": exact_product(inverse_spatial, hopping)}
    return systems, inverse_spatial, full_charge


def exact_winding_onset(systems, inverse_spatial):
    powers = {sign: sp.eye(36) for sign in (1, -1)}
    first_separated_difference = None
    first_closed_difference = None
    for order in range(4):
        delta_power = powers[-1] - powers[1]
        delta_inverse_term = exact_product(delta_power, inverse_spatial)
        # Every row at either of the two source slices is retained.
        if order < 2:
            equal(delta_inverse_term[:24, :24], sp.zeros(24))
        elif order == 2:
            first_separated_difference = delta_inverse_term[12:24, :12]
            assert first_separated_difference != sp.zeros(12)
        if order < 3:
            equal(sp.trace(delta_power), 0)
            equal(delta_inverse_term[:12, :12], sp.zeros(12))
        elif order == 3:
            first_closed_difference = sp.cancel(sp.trace(delta_power))
            assert first_closed_difference != 0
        powers = {sign: exact_product(powers[sign], systems[sign]["temporal_product"])
                  for sign in (1, -1)}
    return first_closed_difference


def complete_pfaffians_and_source_coefficients(systems, full_charge):
    charge_pfaffian = pfaffian(full_charge)
    assert charge_pfaffian != 0
    inverse = {}
    for sign in (1, -1):
        wilson = systems[sign]["wilson"]
        inverse[sign] = wilson.inv(method="DM")
        equal(exact_product(wilson, inverse[sign]), sp.eye(36))
        oriented = sp.cancel(pfaffian(full_charge * wilson) / charge_pfaffian)
        assert oriented.is_Rational and oriented > 0
        # Independent full determinant calculation verifies the Majorana square.
        equal(oriented**2, wilson.det(method="domain-ge"))
    equal(inverse[-1] - inverse[1], exact_product(inverse[-1],
        systems[1]["wilson"] - systems[-1]["wilson"], inverse[1]))

    # All 36 fermion variables remain integrated. The eight source rows
    # are generic exact polynomial tests, not original physical currents.
    rows = sp.Matrix(36, 8, lambda entry, source:
                     int(entry % 8 == source) - int(entry % 11 == (2 * source) % 11))
    assert rows.rank() == 8
    skew = full_charge * systems[-1]["wilson"]
    covariance = exact_product(inverse[-1], full_charge.inv())
    source_covariance = exact_product(rows.T, covariance, rows)
    complete_pfaffian = pfaffian(skew)
    checked_degrees = []
    for pair_count in range(1, 5):
        source_rows = rows[:, :2 * pair_count]
        bordered = skew.row_join(source_rows).col_join(
            (-source_rows.T).row_join(sp.zeros(2 * pair_count)))
        equal(pfaffian(bordered), complete_pfaffian * pfaffian(
            source_covariance[:2 * pair_count, :2 * pair_count]))
        checked_degrees.append(2 * pair_count)
    return checked_degrees


def series_and_connected_response_constants():
    mass = sp.symbols("mass", positive=True)
    onset, pair_count, period = sp.symbols("onset pair_count period", integer=True,
                                         positive=True)
    ratio = 1 / (1 + mass)
    equal(ratio**(onset + 1) / (1 - ratio), 1 / (mass * (1 + mass)**onset))
    equal(ratio**(onset + 2) * ((onset + 1) - onset * ratio) / (1 - ratio)**2,
          (1 + (onset + 1) * mass) / (mass**2 * (1 + mass)**(onset + 1)))
    equal(12 * period**4 * ratio**period / (period * (1 - ratio)),
          12 * period**3 / (mass * (1 + mass)**(period - 1)))
    equal(12 * period**3 / (mass * (1 + mass)**(period - 1))
          .subs(mass, sp.Rational(1, 2592)),
          31104 * period**3 * sp.Rational(2592, 2593)**(period - 1))

    # Directly count derivative placements in complete signed Wick sums.
    def pairings(positions):
        if not positions:
            return [()]
        first, rest = positions[0], positions[1:]
        result = []
        for index, second in enumerate(rest):
            remaining = rest[:index] + rest[index + 1:]
            result.extend((((first, second),) + pairing)
                          for pairing in pairings(remaining))
        return result
    for count in range(1, 5):
        all_pairings = pairings(tuple(range(2 * count)))
        assert len(all_pairings) == sp.factorial2(2 * count - 1)
        assert sum(len(pairing) for pairing in all_pairings) == (
            count * sp.factorial2(2 * count - 1))
    equal((1 + (onset + 1) * mass) / (1 + mass) + pair_count - 1,
          pair_count + onset * mass / (1 + mass))

    # Normalize an arbitrary source coefficient bound to one. The
    # complete mass-score bound and its difference are kept separate.
    density_error = sp.symbols("density_error", nonnegative=True)
    source_difference = 2 * pair_count * ratio**onset
    score_bound = 6 * period**4 / mass
    score_difference = 12 * period**4 * ratio**period / mass
    conditional_derivative_difference = (2 * pair_count / mass) * ratio**onset * (
        pair_count + onset * mass / (1 + mass))
    direct_expression = (conditional_derivative_difference
                         + density_error * pair_count / mass
                         + 2 * source_difference * score_bound
                         + 2 * score_difference
                         + 3 * density_error * score_bound)
    displayed_expression = (2 * pair_count * ratio**onset * (
        pair_count + onset * mass / (1 + mass))
        + 24 * pair_count * period**4 * ratio**onset
        + 24 * period**4 * ratio**period
        + (pair_count + 18 * period**4) * density_error) / mass
    equal(direct_expression, displayed_expression)
    equal(2 * source_difference * 12 * period**4
          + 3 * density_error * 12 * period**4,
          48 * pair_count * period**4 * ratio**onset
          + 36 * period**4 * density_error)


def actual_source_offsets_and_independent_products():
    period, separation = sp.symbols("period separation", integer=True, positive=True)
    for admitted_period in (36, 39, 42):
        cut = admitted_period // 3
        supports = [({0, cut}, cut),
                    ({0, cut - 1, cut, cut + 1}, cut + 1),
                    ({-1, 0, 1, cut - 1, cut, cut + 1}, cut + 2),
                    ({0, cut - 3, cut + 3}, cut + 3),
                    ({-3, 3, cut - 3, cut + 3}, cut + 6),
                    ({-4, 4, cut - 4, cut + 4}, cut + 8)]
        for times, length in supports:
            assert max(times) - min(times) == length
            assert admitted_period - length >= 16
    equal(4 * 12 * 12, 576)
    equal(4 * 6 * 12, 288)
    equal(2 * 576 * 288, 331776)
    equal((period - separation - 1) + (separation - 1), period - 2)
    equal((period - separation) + (separation - 1), period - 1)
    equal(separation + (period - separation - 1), period - 1)
    equal((separation - 1) + (separation - 1), 2 * separation - 2)
    equal(separation + (separation - 1), 2 * separation - 1)
    # Two normalized history densities each have exponent 2B.
    equal(2 * 2 * 12, 48)
    first_derivative, second_derivative, electric_first, electric_second = sp.symbols(
        "first_derivative second_derivative electric_first electric_second")
    equal((first_derivative - 2 * electric_second) * electric_first
          - (second_derivative - 2 * electric_first) * electric_second,
          first_derivative * electric_first - second_derivative * electric_second)

    variable = sp.symbols("variable")
    current = sp.Function("current")(variable)
    numerator = sp.Function("numerator")(variable)
    for power in (1, 2):
        equal(sp.diff(numerator / current**power, variable),
              sp.diff(numerator, variable) / current**power
              - power * numerator * sp.diff(current, variable) / current**(power + 1))


def main():
    provenance_count = source_pins()
    systems, inverse_spatial, full_charge = full_matrix_fixture()
    first_closed_difference = exact_winding_onset(systems, inverse_spatial)
    source_degrees = complete_pfaffians_and_source_coefficients(systems, full_charge)
    series_and_connected_response_constants()
    actual_source_offsets_and_independent_products()
    groups = [
        "complete Clifford, spatial accretivity and unitary temporal hopping",
        "delayed winding in complete slice blocks and full closed traces",
        "full oriented Pfaffians and two/four/six/eight-source coefficients",
        "exact temporal tails and connected mass/coupling response constants",
        "original offsets, electric cancellation and two-history error constants",
    ]
    print(json.dumps({
        "status": "PASS",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/coarse_mass_35",
        "input_commit": "c8b274878f901690f7f3a9e6861bcdaba3c1fdf3",
        "scientific_exact_group_count": len(groups),
        "scientific_exact_groups": groups,
        "source_blob_pins_checked_separately": provenance_count,
        "method_fixture_majorana_dimension": 36,
        "method_fixture_lattice_extents": [3, 1, 1, 1],
        "method_fixture_mass": "1/2",
        "method_fixture_mass_outside_physical_cap": True,
        "full_source_degrees_checked": source_degrees,
        "first_closed_winding_trace_difference_nonzero": first_closed_difference != 0,
        "physical_integrals_evaluated": 0,
        "physical_signed_centers_certified": 0,
        "physical_response_determinant_exclusions": 0,
        "tuned_families_constructed": 0,
        "completion_credit_claimed": 0,
        "scope": "Exact full-matrix method checks and proof algebra; no physical endpoint or asymptotic tuning certificate.",
    }, indent=2))


if __name__ == "__main__":
    main()
