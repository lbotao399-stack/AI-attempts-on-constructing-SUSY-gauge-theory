#!/usr/bin/env python3
"""Exact finite full-matrix checks; no floating-point spectral calculation."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
from pathlib import Path

import sympy as s


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--heat-source", type=Path,
        default=Path(__file__).resolve().parents[2]
        / "b08_kinetic_source_control/kinetic_budget/full_kinetic_reflection_budget.md",
    )
    args = parser.parse_args()
    checks = []

    def check(name, condition, detail=None):
        if not bool(condition):
            raise AssertionError(name)
        checks.append({"name": name, "passed": True, "detail": detail})

    source = args.heat_source.read_bytes()
    check("exact_imported_complete_heat_proof",
          hashlib.sha256(source).hexdigest()
          == "f29a7a0ba6fe2515f62059a5907532d651b383e5bf98a5ec8c4c5d38693c1c3a")
    check("exact_imported_git_blob",
          hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
          == "827c6414bbd730e5a1d6b7727d2b5e5f691d445c")

    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    zero, identity = s.zeros(2), s.eye(2)
    gamma = [zero.row_join(identity).col_join(identity.row_join(zero))]
    gamma += [zero.row_join(s.I * a).col_join((-s.I * a).row_join(zero))
              for a in pauli]
    charge = gamma[2] * gamma[0]
    check("whole_four_spinor_clifford_algebra",
          all(gamma[a] * gamma[b] + gamma[b] * gamma[a]
              == (2 * s.eye(4) if a == b else s.zeros(4))
              for a in range(4) for b in range(4)))
    check("whole_original_charge_relation",
          charge.T == -charge and charge * charge == -s.eye(4)
          and all(g.T * charge == -charge * g for g in gamma))

    sites = list(itertools.product(range(2), repeat=4))
    number = {x: j for j, x in enumerate(sites)}
    holonomy = s.diag(-1, -1, 1)
    check("actual_adjoint_of_fundamental_i_sigma3",
          s.Matrix(3, 3, lambda a, b:
                   s.simplify(s.trace(pauli[a] * (s.I * pauli[2])
                                      * pauli[b] * (s.I * pauli[2]).adjoint()) / 2))
          == holonomy)
    shifts = []
    for mu in range(4):
        shift = s.zeros(48)
        for x in sites:
            y = list(x)
            y[mu] = (y[mu] + 1) % 2
            left, right = number[x], number[tuple(y)]
            block = -holonomy if mu == 0 and x[0] == 1 else s.eye(3)
            shift[3 * left:3 * left + 3, 3 * right:3 * right + 3] = block
        check(f"full_thermal_covariant_shift_{mu}", shift.T * shift == s.eye(48))
        shifts.append(shift)
    kinetic = 4 * s.eye(48) - sum((a + a.T for a in shifts), s.zeros(48)) / 2
    check("complete_kinetic_energy_identity",
          kinetic == sum(((a - s.eye(48)).T * (a - s.eye(48)) / 2
                          for a in shifts), s.zeros(48)))
    full_dirac = s.kronecker_product(kinetic, s.eye(4))
    for mu, shift in enumerate(shifts):
        full_dirac += s.kronecker_product((shift - shift.T) / 2, gamma[mu])
    full_charge = s.kronecker_product(s.eye(48), charge)
    check("all_192_original_coordinates_and_full_skew_matrix",
          full_dirac.shape == (192, 192)
          and (full_charge * full_dirac).T == -full_charge * full_dirac)

    basis = s.zeros(48)
    phases = []
    kinetic_values = []
    spectral_blocks = []
    column = 0
    for color in range(3):
        for momentum in itertools.product(range(2), repeat=4):
            values = [(-1) ** p for p in momentum]
            if color == 2:
                values[0] *= s.I
            for x in sites:
                basis[3 * number[x] + color, column] = s.prod(
                    values[mu] ** x[mu] for mu in range(4))
            real_value = sum(1 - (a + s.conjugate(a)) / 2 for a in values)
            block = real_value * s.eye(4)
            for mu, a in enumerate(values):
                block += (a - s.conjugate(a)) * gamma[mu] / 2
            phases.append(values)
            kinetic_values.extend([real_value] * 4)
            spectral_blocks.append(block)
            column += 1
    check("complete_invertible_color_site_basis", basis.adjoint() * basis == 16 * s.eye(48))
    for mu in range(4):
        check(f"all_48_shift_eigenrelations_{mu}",
              shifts[mu] * basis == basis * s.diag(*[a[mu] for a in phases]))
    full_basis = s.kronecker_product(basis, s.eye(4))
    diagonal_blocks = s.diag(*spectral_blocks)
    check("all_192_full_Wilson_eigenblock_relations",
          full_dirac * full_basis == full_basis * diagonal_blocks)
    check("whole_kernel_has_eight_coordinates",
          len(kinetic_values) == 192 and kinetic_values.count(0) == 8
          and sum(4 - block.rank() for block in spectral_blocks) == 8)

    mass, fugacity = s.symbols("m z", real=True)
    physical_pf = s.prod((mass + 2 * k) ** (4 * s.binomial(4, k)) for k in range(5))
    physical_pf *= s.prod(((mass + 1 + 2 * k) ** 2 + 1) ** (2 * s.binomial(3, k))
                          for k in range(4))
    determinant_blocks = [s.factor((block + mass * s.eye(4)).det())
                          for block in spectral_blocks]
    check("entire_monic_Pfaffian_square",
          s.factor(s.prod(determinant_blocks) / physical_pf ** 2) == 1)
    check("entire_Pfaffian_degree_96", s.degree(physical_pf, mass) == 96)
    check("exact_mass_zero_order_four",
          s.limit(physical_pf / mass ** 4, mass, 0) != 0)
    check("all_real_roots_and_all_remaining_complex_roots",
          sum(4 * s.binomial(4, k) for k in range(5)) == 64
          and sum(4 * s.binomial(3, k) for k in range(4)) == 32
          and all(s.discriminant((mass + 1 + 2 * k) ** 2 + 1, mass) == -4
                  for k in range(4)))
    heat = sum(s.Rational(2) ** (-a) for a in kinetic_values)
    comparison_heat = 12 * s.Rational(5, 4) ** 4
    check("complete_heat_trace_at_log_two", heat == s.Rational(875, 32))
    check("original_thermal_vs_scalar_periodic_heat", heat <= comparison_heat)
    degree_records = []
    for endpoint in [1, 3, 5, 7, 9]:
        def hermitian(value):
            return max(value - endpoint, 0) + fugacity * max(endpoint - value, 0)

        interpolated = s.prod(hermitian(2 * k) ** (4 * s.binomial(4, k))
                              for k in range(5))
        interpolated *= s.prod((hermitian(1 + 2 * k) ** 2 + 1)
                               ** (2 * s.binomial(3, k)) for k in range(4))
        degree = s.degree(interpolated, fugacity)
        correction_rank = sum(int(bool(a < endpoint)) for a in kinetic_values)
        root_count = sum(4 * s.binomial(4, k) for k in range(5) if 2 * k <= endpoint)
        check(f"full_interpolation_endpoints_{endpoint}",
              s.simplify(interpolated.subs(fugacity, -1)
                         - physical_pf.subs(mass, -endpoint)) == 0
              and interpolated.subs(fugacity, -1) == interpolated.subs(fugacity, 1))
        check(f"full_interpolation_degree_rank_{endpoint}", 2 * degree == correction_rank)
        check(f"full_rank_and_mass_root_heat_bounds_{endpoint}",
              degree <= s.Rational(2) ** endpoint * heat / 2
              and root_count <= s.Rational(2) ** endpoint * heat / 2)
        degree_records.append({"negative_mass": -endpoint, "degree": int(degree),
                               "correction_rank": int(correction_rank),
                               "real_Pfaffian_zeros_with_multiplicity": int(root_count)})

    heat_parameter, magnitude, period = s.symbols("s u N", positive=True)
    general = 6 * s.exp(heat_parameter * magnitude) * (
        1 + period * s.sqrt(s.pi / (8 * heat_parameter))) ** 4
    specialized = 6 * s.exp(2) * (1 + period * s.sqrt(s.pi * magnitude / 16)) ** 4
    check("exact_heat_parameter_substitution",
          s.simplify(general.subs(heat_parameter, 2 / magnitude) - specialized) == 0)
    check("exact_bulk_count_constant",
          s.expand(specialized).coeff(period, 4)
          == 3 * s.exp(2) * s.pi ** 2 * magnitude ** 2 / 128)

    proof = Path(__file__).with_name("full_kinetic_degree_and_mass_roots.md")
    result = {
        "schema_version": 1, "status": "passed",
        "input_commit": "2ff35ee69e7c133c65a9efdfd465145e667ff2aa",
        "python": platform.python_version(), "sympy": s.__version__,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "declared_exact_checks": len(checks), "checks": checks,
        "full_matrix_dimension": 192, "interpolation_records": degree_records,
        "finite_scope": "Complete original 2^4 thermal Wilson matrix, full Fourier basis and spinor blocks, whole Pfaffian and kinetic interpolation; rational heat comparisons and exact constants.",
        "analytic_boundary": "The finite period is not an admitted B08 period. The program does not prove arbitrary-volume heat bounds, signed normalization, critical tuning or any milestone completion.",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
