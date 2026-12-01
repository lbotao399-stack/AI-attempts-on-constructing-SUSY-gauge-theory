#!/usr/bin/env python3
"""Exact checks for the conditional selector and complete source diagnostic.

There are two primary algebraic groups. This program neither evaluates a
physical Haar integral nor executes an admitted physical mass grid. It
does not prove the missing rootwise hypothesis or award completion credit.
Run with python -I -B; --check-receipt compares deterministic receipt bytes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT_COMMIT = "9942eea8a4cdf52620a997b54ae41ccb4e47ddd1"
INPUT_TREE = "5781a42cae9591be109955d27a4f18e8b06a3f0b"
I = sp.I


def binding(path: Path) -> dict:
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
    }


def equal(left, right=0):
    if isinstance(left, sp.MatrixBase):
        if right == 0:
            right = sp.zeros(*left.shape)
        assert left.shape == right.shape
        assert all(sp.expand(value) == 0 for value in left - right)
    else:
        assert sp.cancel(left - right) == 0


def source_bindings():
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["input_commit"] == INPUT_COMMIT
    assert registry["input_tree"] == INPUT_TREE
    assert registry["completion_credit"] == "0"
    assert len(registry["sources"]) == 14
    verified = []
    seen = set()
    for source in registry["sources"]:
        assert source["id"] not in seen
        seen.add(source["id"])
        path = (HERE / source["local_path"]).resolve()
        assert path.is_relative_to(REPOSITORY)
        actual = binding(path)
        for key in ("bytes", "sha256", "git_blob_sha"):
            assert source[key] == actual[key], (source["id"], key)
        verified.append({"id": source["id"], **actual})
    return verified


def rootwise_selector_group():
    # These are names for the existing complete physical readouts in the
    # exact algebra, not independently chosen physical coefficients.
    electric, magnetic, mixed, c1, c2, dc1, tau2, partition = sp.symbols(
        "electric magnetic mixed c1 c2 dc1 tau2 partition", real=True
    )
    current_derivative = electric + magnetic + 2 * mixed
    tau1 = -(electric + mixed)
    dc2 = -current_derivative
    s1 = dc2 - 2 * tau1
    s2 = dc1 - 2 * tau2
    raw_p = partition**2 * (s2 * tau1 - s1 * tau2)
    raw_delta = partition**2 * (c1 * tau2 - c2 * tau1)
    wronskian = c1 * dc1 + c2 * current_derivative

    equal(current_derivative * raw_delta - c1 * raw_p,
          -partition**2 * wronskian * tau1)
    equal(-2 * tau1, current_derivative + electric - magnetic)
    # No division by P or by delta is used to obtain this identity.
    equal(raw_delta * current_derivative,
          c1 * raw_p + partition**2 * wronskian
          * (current_derivative + electric - magnetic) / 2)
    equal((current_derivative + electric - magnetic).subs(mixed, -electric), 0)
    equal(current_derivative.subs(mixed, -electric), magnetic - electric)

    # Positive placeholders retain the exact inherited powers and rational
    # W floor without constructing their enormous admitted-N integers.
    cutoff, precision, power24, inverse_partition_floor, wfloor = sp.symbols(
        "cutoff precision power24 inverse_partition_floor wfloor", positive=True
    )
    raw_margin = wfloor / (2 * inverse_partition_floor)
    lipschitz = 32 * power24
    cell_bound = (32 * cutoff * power24 * inverse_partition_floor
                  / (81 * precision * wfloor))
    cap_width = sp.Rational(1, 1296)
    equal(cap_width / cell_bound,
          precision * raw_margin / (8 * cutoff * lipschitz))
    error = precision * wfloor / (32 * cutoff * inverse_partition_floor)
    equal(error, precision * raw_margin / (16 * cutoff))
    exact_numerator_bound = precision * raw_margin / (8 * cutoff)
    exact_denominator_floor = raw_margin * (1 - precision / (8 * cutoff))
    interval_numerator_bound = exact_numerator_bound + 2 * error
    interval_denominator_floor = exact_denominator_floor - 2 * error
    equal(interval_numerator_bound, precision * raw_margin / (4 * cutoff))
    equal(interval_denominator_floor, raw_margin * (1 - precision / (4 * cutoff)))
    certified_ratio_bound = cutoff * interval_numerator_bound / interval_denominator_floor
    equal(precision / 3 - certified_ratio_bound,
          precision * (cutoff - precision) / (3 * (4 * cutoff - precision)))
    # With cutoff >= 36 and 0 < precision <= 1, the displayed difference
    # is positive; the proof uses the weaker precision/cutoff <= 1.
    assert sp.Rational(288, 15) == sp.Rational(96, 5) < 32
    assert 15 + sp.Rational(1, 2592) < 16
    assert sp.Rational(1, 36) < 1

    n, j, divisible_index = sp.symbols("n j divisible_index", integer=True, positive=True)
    degree = 12 * n**4 - 2 * n / 3 - 1
    fallback_point = -sp.Rational(1, 2592) + j / (1296 * degree)
    equal(fallback_point.subs(j, 0), -sp.Rational(1, 2592))
    equal(fallback_point.subs(j, degree), sp.Rational(1, 2592))
    equal(degree.subs(n, 3 * divisible_index),
          972 * divisible_index**4 - 2 * divisible_index - 1)
    equal(degree + 1, 12 * n**4 - 2 * n / 3)
    for actual_cutoff in (36, 39, 42, 48):
        actual_degree = degree.subs(n, actual_cutoff)
        assert actual_degree.is_Integer and actual_degree > 0
    return {
        "name": "rootwise_complete_response_identity_and_total_selector",
        "status": "PASS",
        "checks": [
            "full original two-readout numerator and determinant normalization",
            "rootwise Wronskian identity and inherited electric-magnetic comparison",
            "complex-circle Cauchy constant and exact cap inclusion",
            "finite grid spacing and doubled certified-enclosure errors",
            "strict certified residual margin",
            "degree-plus-one fallback grid endpoints and complete count",
        ],
        "actual_physical_root_established": False,
        "actual_physical_grid_executed": False,
    }


def complete_kernel_source_group():
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -I], [I, 0]]),
        sp.diag(1, -1),
    )
    generators = tuple(-I * sigma / 2 for sigma in pauli)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        sp.BlockMatrix([[sp.zeros(2), I * sigma],
                        [-I * sigma, sp.zeros(2)]]).as_explicit()
        for sigma in pauli
    )
    for mu in range(4):
        equal(gamma[mu].H, gamma[mu])
        for nu in range(4):
            equal(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                  2 * int(mu == nu) * sp.eye(4))
    for color in range(3):
        for other_color in range(3):
            equal(sp.trace(generators[color] * generators[other_color]),
                  -sp.Rational(int(color == other_color), 2))

    temporal_cos, temporal_sin, spatial_cos, spatial_sin = sp.symbols(
        "temporal_cos temporal_sin spatial_cos spatial_sin", real=True
    )
    polynomial_variables = (temporal_cos, temporal_sin, spatial_cos, spatial_sin)
    unit_relations = sp.groebner(
        [temporal_cos**2 + temporal_sin**2 - 1,
         spatial_cos**2 + spatial_sin**2 - 1],
        *polynomial_variables, extension=I,
    )

    def reduced(expression):
        return unit_relations.reduce(sp.expand(expression))[1]

    def constrained_equal(left, right=0):
        if isinstance(left, sp.MatrixBase):
            if right == 0:
                right = sp.zeros(*left.shape)
            assert left.shape == right.shape
            assert all(reduced(value) == 0 for value in left - right)
        else:
            assert reduced(left - right) == 0

    links = (
        temporal_cos * sp.eye(2) + 2 * temporal_sin * generators[2],
        spatial_cos * sp.eye(2) + 2 * spatial_sin * generators[0],
        spatial_cos * sp.eye(2) + 2 * spatial_sin * generators[1],
        sp.eye(2),
    )
    for link in links:
        constrained_equal(link.H * link, sp.eye(2))
        constrained_equal(link.det(), 1)
    adjoint_links = tuple(sp.Matrix(3, 3, lambda row, column: sp.expand(
        -2 * sp.trace(generators[row] * link * generators[column] * link.H)
    )) for link in links)
    for rotation in adjoint_links:
        constrained_equal(rotation.T * rotation, sp.eye(3))

    # Every original leaf is multiplied in order. U^-1=U^dagger follows
    # from the checked unit relations. There are 6 planes x 4 leaves.
    curvatures = {}
    leaves_evaluated = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            paths = (
                ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
            )
            field = sp.zeros(2)
            for path in paths:
                leaf = sp.eye(2)
                for direction, orientation in path:
                    leaf *= links[direction] if orientation == 1 else links[direction].H
                field += leaf - leaf.H
                leaves_evaluated += 1
            field = field.applyfunc(sp.expand) / 8
            equal(field.H, -field)
            equal(sp.trace(field), 0)
            curvatures[mu, nu] = field

    expected = {
        (0, 1): 4 * temporal_cos * temporal_sin * spatial_cos * spatial_sin * generators[1],
        (0, 2): -4 * temporal_cos * temporal_sin * spatial_cos * spatial_sin * generators[0],
        (0, 3): sp.zeros(2),
        (1, 2): 4 * spatial_cos**2 * spatial_sin**2 * generators[2],
        (1, 3): sp.zeros(2),
        (2, 3): sp.zeros(2),
    }
    assert set(curvatures) == set(expected)
    for plane, field in curvatures.items():
        equal(field, expected[plane])
    assert leaves_evaluated == 24

    # Matrices are the complete 4-output x (4-spinor times 3-color) rows.
    electric = sp.zeros(4, 12)
    magnetic = sp.zeros(4, 12)
    s0_direct = sp.zeros(4, 12)
    t0_direct = sp.zeros(4, 12)
    for (mu, nu), field in curvatures.items():
        color_row = sp.Matrix([[sp.expand(-2 * sp.trace(t * field)) for t in generators]])
        blade = gamma[mu] * gamma[nu]
        full_row = sp.kronecker_product(blade, color_row)
        if mu == 0:
            electric += full_row
            t0_direct += sp.kronecker_product(gamma[nu], color_row)
        else:
            magnetic += full_row
        s0_direct += sp.kronecker_product(blade * gamma[0], color_row)
    equal(t0_direct, gamma[0] * electric)
    equal(s0_direct, gamma[0] * (electric + magnetic) - 2 * t0_direct)
    source_rows = (electric, magnetic, electric + magnetic, t0_direct, s0_direct)

    mass = spatial_cos**2 - spatial_sin**2 - 1
    rotation_sine = 2 * spatial_cos * spatial_sin
    temporal_phase = temporal_cos**2 - temporal_sin**2 + 2 * I * temporal_cos * temporal_sin
    equal(temporal_phase, (temporal_cos + I * temporal_sin)**2)
    constrained_equal(temporal_phase * sp.conjugate(temporal_phase), 1)
    constrained_equal(rotation_sine**2, -2 * mass - mass**2)

    kernel_vectors = 0
    output_equalities = 0
    for sign in (1, -1):
        phase = temporal_phase if sign == 1 else sp.conjugate(temporal_phase)
        shifts = (phase * adjoint_links[0], *adjoint_links[1:])
        color_vector = sp.Matrix([1, sign * I, 0])
        full_spinor_embedding = sp.kronecker_product(sp.eye(4), color_vector)
        constrained_equal(shifts[0] * color_vector, color_vector)
        constrained_equal(shifts[0].H * color_vector, color_vector)
        constrained_equal(shifts[3] * color_vector, color_vector)

        wilson_part = sum((sp.eye(12) - sp.kronecker_product(
            sp.eye(4), (shift + shift.H) / 2) for shift in shifts), sp.zeros(12))
        skew_part = sum((sp.kronecker_product(gamma[mu], (shift - shift.H) / 2)
                         for mu, shift in enumerate(shifts)), sp.zeros(12))
        dirac = mass * sp.eye(12) + wilson_part + skew_part
        direct_dirac = (mass + 4) * sp.eye(12) - sum((
            sp.kronecker_product(sp.eye(4) - gamma[mu], shift)
            + sp.kronecker_product(sp.eye(4) + gamma[mu], shift.H)
            for mu, shift in enumerate(shifts)), sp.zeros(12)) / 2
        equal(dirac, direct_dirac)
        annihilator = sign * I * gamma[1] - gamma[2]
        constrained_equal((mass * sp.eye(12) + wilson_part) * full_spinor_embedding)
        constrained_equal(skew_part * full_spinor_embedding,
                          sp.kronecker_product(rotation_sine * annihilator,
                                               sp.Matrix([0, 0, 1])))
        equal(electric * full_spinor_embedding,
              4 * temporal_cos * temporal_sin * spatial_cos * spatial_sin
              * gamma[0] * annihilator)
        equal(magnetic * full_spinor_embedding, sp.zeros(4))
        full_spinor_nullspace = annihilator.nullspace()
        assert annihilator.rank() == 2 and len(full_spinor_nullspace) == 2
        assert sp.Matrix.hstack(*full_spinor_nullspace).rank() == 2
        for spinor in full_spinor_nullspace:
            assert spinor.shape == (4, 1)
            vector = full_spinor_embedding * spinor
            assert vector.shape == (12, 1) and vector != sp.zeros(12, 1)
            constrained_equal(dirac * vector)
            for source in source_rows:
                equal(source * vector, sp.zeros(4, 1))
                output_equalities += 4
            kernel_vectors += 1

    # The exact Fourier eigenfunctions are defined on the original N^4
    # lattice. This is the original antiperiodic seam, for either phase.
    cutoff = sp.symbols("cutoff", integer=True, positive=True)
    time_site = sp.symbols("time_site", integer=True)
    for sign in (1, -1):
        assert sp.simplify(
            sp.exp(sign * I * sp.pi * (time_site + cutoff) / cutoff)
            + sp.exp(sign * I * sp.pi * time_site / cutoff)
        ) == 0
        assert sp.simplify(
            -sp.exp(-sign * I * sp.pi * (cutoff - 1) / cutoff)
            - sp.exp(sign * I * sp.pi / cutoff)
        ) == 0
    assert kernel_vectors == 4 and output_equalities == 80
    return {
        "name": "complete_constant_link_dirac_kernel_and_original_clover_sources",
        "status": "PASS",
        "full_spinor_outputs": 4,
        "full_adjoint_colors": 3,
        "wilson_matrix_shape": [12, 12],
        "clover_planes": 6,
        "ordered_clover_leaves_evaluated": leaves_evaluated,
        "temporal_phases_checked": 2,
        "independent_test_vectors_per_phase": 2,
        "complete_source_rows_checked": 5,
        "source_output_zero_equalities": output_equalities,
        "original_antiperiodic_seam_checked": True,
        "physical_field_or_integration_space_changed": False,
        "all_background_kernel_vectors_classified": False,
        "physical_gauge_integral_evaluated": False,
    }


def report():
    verified_sources = source_bindings()
    groups = [rootwise_selector_group(), complete_kernel_source_group()]
    artifacts = {}
    for name in (
        "source_registry.json",
        "rootwise_electric_margin_and_total_selector.md",
        "complete_source_on_negative_mass_kernel.md",
        Path(__file__).name,
    ):
        artifacts[name] = binding(HERE / name)
    return {
        "schema": 1,
        "status": "PASS",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "primary_method_group_count": len(groups),
        "primary_method_groups": groups,
        "verified_sources": verified_sources,
        "artifacts": artifacts,
        "actual_critical_or_residual_sequence_proved": False,
        "physical_existence_hypothesis_remains_open": True,
        "completion_credit": "0",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipt", type=Path)
    args = parser.parse_args()
    encoded = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.check_receipt:
        assert args.check_receipt.read_bytes() == encoded, "receipt bytes differ"
        print("PASS: 2 exact algebraic groups; receipt matches byte for byte; physical existence remains open.")
    else:
        print(encoded.decode("utf-8"), end="")


if __name__ == "__main__":
    main()
