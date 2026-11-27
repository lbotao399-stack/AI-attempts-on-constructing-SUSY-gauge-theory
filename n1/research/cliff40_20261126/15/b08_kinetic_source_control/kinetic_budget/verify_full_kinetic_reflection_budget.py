#!/usr/bin/env python3
"""Exact finite controls for the full Wilson kinetic-reflection budget.

The arbitrary-volume heat inequality is analytic, not inferred from fixtures.
No floating-point exponential or eigensolver is used.
"""
import hashlib
import itertools
import json
import platform
from pathlib import Path

import sympy as sp


def main():
    checks = []

    def check(condition, name, **details):
        if not bool(condition):
            raise AssertionError(name)
        checks.append({"name": name, "passed": True, **details})

    rotations = [
        sp.eye(3),
        sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
        sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),
    ]
    for j, rotation in enumerate(rotations):
        check(rotation.T * rotation == sp.eye(3) and rotation.det() == 1,
              f"proper_adjoint_rotation_{j}")
    check(rotations[1] * rotations[2] != rotations[2] * rotations[1],
          "noncommuting_link_rotations")

    sites = list(itertools.product(range(2), repeat=4))
    site_index = {site: j for j, site in enumerate(sites)}
    shifts = []
    scalar_shifts = []
    for direction in range(4):
        shift = sp.zeros(48)
        scalar_shift = sp.zeros(16)
        for site in sites:
            neighbor = list(site)
            neighbor[direction] = (neighbor[direction] + 1) % 2
            neighbor = tuple(neighbor)
            left, right = site_index[site], site_index[neighbor]
            rotation = rotations[(direction + sum((j + 1) * x
                                                    for j, x in enumerate(site))) % 4]
            seam = -1 if direction == 0 and site[0] == 1 else 1
            shift[3 * left:3 * left + 3, 3 * right:3 * right + 3] = seam * rotation
            scalar_shift[left, right] = 1
        shifts.append(shift)
        scalar_shifts.append(scalar_shift)
        check(shift.T * shift == sp.eye(48),
              f"complete_color_shift_unitarity_{direction}")

    adjacency = sum((shift + shift.T for shift in shifts), sp.zeros(48))
    scalar_adjacency = sum((shift + shift.T for shift in scalar_shifts), sp.zeros(16))
    kinetic = 4 * sp.eye(48) - adjacency / 2
    kinetic_form = sum(((shift - sp.eye(48)).T * (shift - sp.eye(48)) / 2
                        for shift in shifts), sp.zeros(48))
    check(kinetic == kinetic_form, "exact_complete_covariant_form")
    check(kinetic.T == kinetic, "complete_hermitian_kinetic_matrix")
    check(sp.trace(kinetic) * 4 == 768,
          "all_192_spinor_color_site_coordinates_retained")

    # The scalar periodic comparison has eigenvalues 8-4j with multiplicity C(4,j).
    # Both matrix powers are complete. The factor four is the exact spin identity.
    actual_power, comparison_power = sp.eye(48), sp.eye(16)
    walk_records = []
    for power in range(13):
        actual_trace = 4 * sp.trace(actual_power)
        comparison_trace = 12 * sp.trace(comparison_power)
        exact_fourier_trace = 12 * sum(sp.binomial(4, j) * (8 - 4 * j) ** power
                                       for j in range(5))
        check(comparison_trace == exact_fourier_trace and
              abs(actual_trace) <= comparison_trace,
              f"full_closed_walk_trace_coefficient_{power}")
        walk_records.append({"power": power, "full_actual_trace": str(actual_trace),
                             "full_periodic_comparison": str(comparison_trace)})
        actual_power *= adjacency
        comparison_power *= scalar_adjacency

    temporal_flat = sp.zeros(16)
    for site in sites:
        neighbor = ((site[0] + 1) % 2,) + site[1:]
        temporal_flat[site_index[site], site_index[neighbor]] = -1 if site[0] == 1 else 1
    check(temporal_flat ** 2 == -sp.eye(16), "antiperiodic_thermal_seam_retained")

    # Complete free 3^4 spectrum in an allowed flat temporal holonomy i sigma_3.
    # Two adjoint colors have periodic net transport, the third remains thermal.
    periodic_cosines = [sp.Integer(1), -sp.Rational(1, 2), -sp.Rational(1, 2)]
    thermal_cosines = [sp.Rational(1, 2), -sp.Integer(1), sp.Rational(1, 2)]
    eigenvalues = []
    for color in range(3):
        time_cosines = periodic_cosines if color < 2 else thermal_cosines
        for momentum in itertools.product(range(3), repeat=4):
            value = 1 - time_cosines[momentum[0]]
            value += sum(1 - periodic_cosines[momentum[direction]] for direction in range(1, 4))
            eigenvalues.extend([value] * 4)
    check(len(eigenvalues) == 972 and min(eigenvalues) == 0 and
          all(value >= 0 for value in eigenvalues), "full_972_coordinate_spectrum")
    check(eigenvalues.count(0) == 8, "full_zero_eigenvalue_multiplicity_eight")
    mass = -sp.Rational(1, 2592)
    surplus = sum(abs(value + mass) - (value + mass) for value in eigenvalues)
    uniform_surplus = 24 * 3 ** 4 * abs(mass)
    check(surplus == sp.Rational(1, 162), "exact_kinetic_surplus_one_over_162")
    check(uniform_surplus == sp.Rational(3, 4), "exact_uniform_surplus_three_over_four")
    check(surplus < uniform_surplus and surplus / uniform_surplus == sp.Rational(2, 243),
          "strict_full_matrix_improvement_ratio")
    check(all(abs(value + mass) <= value + abs(mass) for value in eigenvalues),
          "all_eigenvalue_majorant_comparisons")

    mu, n, e = sp.symbols("mu n e", positive=True)
    chosen = 8 * e ** 2 * mu * (1 + n * sp.sqrt(sp.pi * mu / 24)) ** 4
    check(sp.expand(chosen).coeff(n, 4) == e ** 2 * sp.pi ** 2 * mu ** 3 / 72,
          "exact_bulk_constant_one_over_72")
    check(sp.simplify(chosen / (24 * n ** 4 * mu) -
                      e ** 2 * (1 / n + sp.sqrt(sp.pi * mu / 24)) ** 4 / 3) == 0,
          "exact_uniform_comparison_ratio")
    s = sp.symbols("s", positive=True)
    check(sp.simplify((24 * sp.exp(s * mu - 1) / s).subs(s, 3 / mu) -
                      8 * sp.exp(2) * mu) == 0,
          "exact_heat_parameter_substitution")
    y = sp.symbols("y", positive=True)
    check(sp.simplify(sp.diff(y * sp.exp(-s * y), y) -
                      sp.exp(-s * y) * (1 - s * y)) == 0,
          "scalar_exponential_majorant_derivative")

    epsilon, h = sp.symbols("epsilon h", positive=True)
    charge = sp.Matrix([[0, 1], [-1, 0]])
    original = epsilon * sp.eye(2)
    changed = (epsilon + h) * sp.eye(2)
    check(sp.trace(changed - original) == 2 * h,
          "near_kernel_fixture_fixed_trace_perturbation")
    check(sp.simplify((charge * changed)[0, 1] / (charge * original)[0, 1] -
                      (1 + h / epsilon)) == 0,
          "near_kernel_fixture_exact_pfaffian_ratio")
    check(sp.limit(1 + h / epsilon, epsilon, 0, dir="+") == sp.oo,
          "trace_budget_does_not_bound_relative_pfaffian")

    proof = Path(__file__).with_name("full_kinetic_reflection_budget.md")
    result = {
        "schema_version": 1,
        "status": "passed",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "declared_exact_checks": len(checks),
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "finite_scope": "Complete 2^4 covariant kinetic matrix with all four spinors; full 972-eigenvalue 3^4 thermal-holonomy fixture; scalar identities and near-kernel normalization negative control.",
        "analytic_boundary": "No finite check proves arbitrary-volume heat bounds, a physical source normalization bound, critical mass tuning or milestone closure.",
        "full_walk_coefficients": walk_records,
        "checks": checks,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
