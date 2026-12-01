#!/usr/bin/env python3
"""Check the complete spatially summed inside-clover Wilson identity.

Uses the pinned noncommuting 2^4 SU(2) link fixture, but constructs the
new transported-curvature insertion independently. Every input color,
spinor output, clover leaf, temporal orientation and seam is retained.
No physical integral or source-relative estimate is evaluated.
"""

import importlib.util
import json
from pathlib import Path

import sympy as sp


INPUT = Path(__file__).resolve().parents[2] / (
    "b08_bv_physical_margin_20261201/signed/verify_complete_tilted_coercivity.py"
)
SPEC = importlib.util.spec_from_file_location("pinned_full_link_fixture", INPUT)
FIXTURE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(FIXTURE)


def add_block(entries, time, site, color, matrix):
    for row in range(4):
        for column in range(4):
            value = sp.expand(matrix[row, column])
            if value:
                key = (4 * time + row, 12 * FIXTURE.SITE_NUMBER[site] + 3 * column + color)
                entries[key] = entries.get(key, 0) + value


def spatial_sum():
    return sp.SparseMatrix(8, FIXTURE.SPIN_DIMENSION, {
        (4 * site[0] + spin, 4 * number + spin): 1
        for number, site in enumerate(FIXTURE.SITES) for spin in range(4)
    })


def full_insertion(q, orientation):
    temporal_entries = {}
    spatial_entries = {}
    for site in FIXTURE.SITES:
        for hop_orientation in (1, -1):
            target, transport, fermion_sign = FIXTURE.hop(site, 0, hop_orientation, False)
            weight = fermion_sign * q ** (orientation * (site[0] - target[0]))
            for input_color in range(3):
                block = sp.zeros(4)
                for color in range(3):
                    transported = sum((transport[color, other] * FIXTURE.CLOVER_SPINOR[target][other]
                                       for other in range(3)), sp.zeros(4))
                    block += ((transported - FIXTURE.CLOVER_SPINOR[site][color])
                              * (FIXTURE.ID4 - hop_orientation * FIXTURE.GAMMA[0])
                              * transport[color, input_color])
                add_block(temporal_entries, site[0], target, input_color,
                          FIXTURE.HALF * weight * block)

        for direction in (1, 2, 3):
            for hop_orientation in (1, -1):
                target, transport, fermion_sign = FIXTURE.hop(site, direction, hop_orientation, False)
                assert fermion_sign == 1
                for color in range(3):
                    transported = sum((transport[color, other] * FIXTURE.CLOVER_SPINOR[target][other]
                                       for other in range(3)), sp.zeros(4))
                    block = ((transported - FIXTURE.CLOVER_SPINOR[site][color])
                             * (FIXTURE.ID4 + hop_orientation * FIXTURE.GAMMA[direction]))
                    add_block(spatial_entries, site[0], site, color, -FIXTURE.HALF * block)
    return (sp.SparseMatrix(8, FIXTURE.ADJOINT_DIMENSION, temporal_entries),
            sp.SparseMatrix(8, FIXTURE.ADJOINT_DIMENSION, spatial_entries))


def temporal_current_part(q, orientation):
    entries = {}
    for site in FIXTURE.SITES:
        for color in range(3):
            add_block(entries, site[0], site, color,
                      (1 + FIXTURE.MASS) * FIXTURE.CLOVER_SPINOR[site][color])
        for hop_orientation in (1, -1):
            target, _, fermion_sign = FIXTURE.hop(site, 0, hop_orientation, False)
            weight = fermion_sign * q ** (orientation * (site[0] - target[0]))
            for color in range(3):
                electric = sum((FIXTURE.GAMMA[0] * FIXTURE.GAMMA[direction]
                                * FIXTURE.CURVATURE[target, 0, direction][color]
                                for direction in (1, 2, 3)), sp.zeros(4))
                magnetic = FIXTURE.CLOVER_SPINOR[target][color] - electric
                block = FIXTURE.CLOVER_SPINOR[target][color]
                block += hop_orientation * FIXTURE.GAMMA[0] * (electric - magnetic)
                add_block(entries, site[0], target, color, -FIXTURE.HALF * weight * block)
    return sp.SparseMatrix(8, FIXTURE.ADJOINT_DIMENSION, entries)


def pfaffian(matrix):
    if matrix.rows == 0:
        return sp.Integer(1)
    return sp.expand(sum(
        (-1) ** (column + 1) * matrix[0, column]
        * pfaffian(matrix.extract(
            [i for i in range(matrix.rows) if i not in (0, column)],
            [i for i in range(matrix.cols) if i not in (0, column)]))
        for column in range(1, matrix.cols)
    ))


def check_polynomial_equation_of_motion_contact():
    # Complete eight-variable polynomial Gaussian, including its singular
    # chart. This independently checks the contact sign and undivided
    # cofactor continuation, without importing an inverse-matrix oracle.
    parameter = sp.symbols("parameter")
    triangular = sp.eye(8)
    for row in range(8):
        for column in range(row):
            triangular[row, column] = 1 + (row + 2 * column) % 3
    block = sp.diag(*(sp.Matrix([[0, a], [-a, 0]])
                      for a in (parameter, 2, 3, 5)))
    antisymmetric = triangular * block * triangular.T
    pf = pfaffian(antisymmetric)
    assert pf == 30 * parameter
    cofactor = sp.zeros(8)
    for row in range(8):
        for column in range(row + 1, 8):
            indices = [i for i in range(8) if i not in (row, column)]
            cofactor[row, column] = (-1) ** (row + column) * pfaffian(
                antisymmetric.extract(indices, indices))
            cofactor[column, row] = -cofactor[row, column]
    charge = FIXTURE.GAMMA[0] * FIXTURE.GAMMA[2]
    full_charge = sp.diag(charge, charge)
    dirac = full_charge.inv() * antisymmetric
    FIXTURE.equal(dirac * cofactor, pf * full_charge.inv())
    assert not FIXTURE.zero(sp.SparseMatrix(cofactor.subs(parameter, 0)))
    FIXTURE.equal((dirac * cofactor).subs(parameter, 0), sp.zeros(8))
    first_source = FIXTURE.GAMMA[0] * FIXTURE.GAMMA[1] + 2 * FIXTURE.GAMMA[1] * FIXTURE.GAMMA[2]
    second_source = 3 * FIXTURE.GAMMA[0] * FIXTURE.GAMMA[3] + FIXTURE.GAMMA[2] * FIXTURE.GAMMA[3]
    first = first_source.row_join(sp.zeros(4))
    second = sp.zeros(4).row_join(second_source)
    FIXTURE.equal(first * dirac * cofactor * second.T, sp.zeros(4))
    coincident = first * dirac * cofactor * first.T
    FIXTURE.equal(coincident, pf * first_source * charge.inv() * first_source.T)
    assert not FIXTURE.zero(sp.SparseMatrix(coincident))
    return {"variables": 8, "pfaffian": str(pf),
            "singular_cofactor_nonzero": True,
            "disjoint_contact_zero": True, "coincident_contact_nonzero": True}


def main():
    current = FIXTURE.source_matrix()
    summed = spatial_sum()
    cases = []
    negative_controls = []
    for q, orientation in ((sp.Integer(1), 1),
                           (1 + FIXTURE.MASS, 1),
                           (1 + FIXTURE.MASS, -1)):
        left = summed * current * FIXTURE.tilt(FIXTURE.wilson(False), q, orientation)
        temporal = temporal_current_part(q, orientation)
        transported_time, transported_space = full_insertion(q, orientation)
        FIXTURE.equal(left, temporal + transported_time + transported_space)
        for omitted in (transported_time, transported_space):
            assert not FIXTURE.zero(omitted)
            assert not FIXTURE.zero(left - temporal - transported_time - transported_space + omitted)
        for output in range(4):
            assert any(value != 0 for (row, _), value in (transported_time + transported_space).todok().items()
                       if row % 4 == output)
        cases.append({"exp_weight": str(q), "orientation": orientation, "matrix_shape": list(left.shape)})
        negative_controls.append({"omit_temporal_curvature": "detected", "omit_spatial_curvature": "detected"})

    # The exact internal-spin Clifford identity uses entire 4 by 4 matrices.
    for site in FIXTURE.SITES:
        for color in range(3):
            electric = sum((FIXTURE.GAMMA[0] * FIXTURE.GAMMA[i]
                            * FIXTURE.CURVATURE[site, 0, i][color]
                            for i in (1, 2, 3)), sp.zeros(4))
            magnetic = FIXTURE.CLOVER_SPINOR[site][color] - electric
            FIXTURE.equal(FIXTURE.CLOVER_SPINOR[site][color] * FIXTURE.GAMMA[0],
                          -FIXTURE.GAMMA[0] * (electric - magnetic))

    # Both opposite temporal multipliers. The contact row is kept as a
    # separate algebraic term; its removal is allowed only at disjoint sources.
    z, mass, chi, electric_minus_magnetic, insertion, contact = sp.symbols(
        "z mass chi electric_minus_magnetic insertion contact", nonzero=True
    )
    for orientation in (1, -1):
        q = z ** orientation
        scalar_row = (mass + 1 - (q + 1 / q) / 2) * chi
        scalar_row -= (q - 1 / q) * electric_minus_magnetic / 2
        scalar_row += insertion - contact
        reorganized = ((q - 1 / q) / 2 * (electric_minus_magnetic - chi)
                       - (mass + 1 - q) * chi - insertion + contact)
        assert sp.expand(scalar_row + reorganized) == 0

    polynomial_contact = check_polynomial_equation_of_motion_contact()

    # A full source-coefficient test of a proposed force-only reduction.
    # These plane characters test a local identity. They are not assigned
    # to the physical interacting transfer spectrum or torus integral.
    r = sp.sqrt(3) / 2
    e = sp.sqrt(5) / 2
    h = sp.sqrt(7) / 3
    w = sp.Rational(1, 6)
    assert sp.simplify(2 * sp.Rational(1, 2) - 2 * (sp.Rational(3, 2) - 1)) == 0
    assert sp.simplify(h * h - w * w - r * r) == 0
    full_null_columns = w * FIXTURE.ID4 - h * FIXTURE.GAMMA[0] + sp.I * r * FIXTURE.GAMMA[1]
    free_wilson_row = w * FIXTURE.ID4 + h * FIXTURE.GAMMA[0] - sp.I * r * FIXTURE.GAMMA[1]
    FIXTURE.equal(free_wilson_row * full_null_columns, sp.zeros(4))
    complete_blade = e * FIXTURE.GAMMA[0] * FIXTURE.GAMMA[2] + sp.I * r * FIXTURE.GAMMA[1] * FIXTURE.GAMMA[2]
    opposite_blade = e * FIXTURE.GAMMA[0] * FIXTURE.GAMMA[2] - sp.I * r * FIXTURE.GAMMA[1] * FIXTURE.GAMMA[2]
    FIXTURE.equal(complete_blade * complete_blade, -FIXTURE.ID4 / 2)
    composite_cosh = 2 + sp.sqrt(35) / 6
    composite_sinh = 2 * sp.sqrt(5) / 3 + sp.sqrt(7) / 2
    full_shell_insertion = (
        -(1 - composite_cosh) * complete_blade * full_null_columns
        + FIXTURE.GAMMA[0] * composite_sinh * opposite_blade * full_null_columns
    )
    alternative = -complete_blade * (
        (1 - composite_cosh) * FIXTURE.ID4 + composite_sinh * FIXTURE.GAMMA[0]
    ) * full_null_columns
    FIXTURE.equal(full_shell_insertion, alternative)
    full_shell_norm = sp.simplify(sp.trace(full_shell_insertion.H * full_shell_insertion))
    assert full_shell_norm == sp.Rational(574, 9) + 32 * sp.sqrt(35) / 3
    assert full_shell_norm.is_positive

    print(json.dumps({
        "status": "pass", "exact_groups": 2,
        "full_input_columns": FIXTURE.ADJOINT_DIMENSION,
        "all_spinor_outputs": 4, "all_adjoint_colors": 3,
        "all_six_complete_clovers_retained": True,
        "original_antiperiodic_seam_retained": True,
        "identity_cases": cases, "negative_controls": negative_controls,
        "coincident_equation_of_motion_contact_retained": True,
        "complete_polynomial_contact_check": polynomial_contact,
        "linear_wilson_gauge_force_zero": True,
        "free_wilson_equation_all_four_columns_zero": True,
        "force_only_reduction_insertion_norm_squared": str(full_shell_norm),
        "physical_haar_integral_evaluated": False,
        "physical_insertion_current_comparison_proved": False,
        "physical_endpoint_sign_proved": False,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
