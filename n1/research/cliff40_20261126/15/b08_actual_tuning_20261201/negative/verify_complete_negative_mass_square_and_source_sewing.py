#!/usr/bin/env python3
"""Exact full-state algebra checks; no interacting gauge integral is evaluated.

Group 1 retains the inherited 192-coordinate rational-link lattice,
every thermal seam, four spinor positions, three adjoint colors, all
24 oriented commutators, and the complete open-boundary corrections.
Group 2 checks the entire twelve-coordinate Majorana cofactor mass
polynomial with a complete four-leaf, six-plane source and four outputs.
The one-cell auxiliary check is not a physical required-cutoff witness.
Run with python -I -B; arithmetic is exact throughout.
"""

from functools import lru_cache
import hashlib
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
ISSUE_ROOT = HERE.parents[1]
FIXTURE = ISSUE_ROOT / "b08_bv_physical_margin_20261201/signed/verify_complete_tilted_coercivity.py"
FIXTURE_SHA256 = "fc5f3c5e34d63348fab187cbc5f7a12fc57db3a3d9fd9561a5f7f4621a9b93a2"
FIXTURE_BLOB = "69f5d8a3c6820c52a445aa631ac0b0cf6a00a258"
NOTE = HERE / "complete_negative_mass_square_and_source_sewing.md"
RESEARCH_INPUT = "9942eea8a4cdf52620a997b54ae41ccb4e47ddd1"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def zero(matrix):
    return all(sp.expand(value) == 0 for value in sp.SparseMatrix(matrix).todok().values())


def equal(left, right):
    assert left.shape == right.shape
    assert zero(left - right)


def commutator(left, right):
    return left * right - right * left


def require_nonzero(matrix):
    assert not zero(matrix)


def full_square_group(fixture):
    size = fixture.ADJOINT_DIMENSION
    assert size == 192
    identity = sp.SparseMatrix(sp.eye(size))
    empty = sp.SparseMatrix(size, size, {})
    gamma = tuple(sp.SparseMatrix(sp.kronecker_product(
        sp.eye(len(fixture.SITES)), matrix, sp.eye(3)
    )) for matrix in fixture.GAMMA)
    mass = -sp.Rational(1, 2592)
    partner = -mass / (1 + mass)
    assert partner == sp.Rational(1, 2591)
    assert -mass * (mass + 2) == sp.Rational(5183, 6718464)
    assert 18 * (mass + 2) ** 2 == sp.Rational(26863489, 373248)
    assert mass ** 2 / 2 == sp.Rational(1, 13436928)

    # Universal scalar coefficients of the noncommutative polarized identity.
    symbolic_mass = sp.Symbol("m", real=True)
    assert sp.expand((1 + symbolic_mass) ** 2
                     - symbolic_mass * (symbolic_mass + 2)) == 1
    assert sp.expand(1 + symbolic_mass * (symbolic_mass + 2)
                     - (1 + symbolic_mass) ** 2) == 0

    clifford_norm_checks = 0
    for first, second in combinations(range(4), 2):
        for left_sign, right_sign in product((-1, 1), repeat=2):
            coefficient = (left_sign * fixture.GAMMA[first]
                           - right_sign * fixture.GAMMA[second]
                           - left_sign * right_sign
                           * fixture.GAMMA[first] * fixture.GAMMA[second])
            hermitian = left_sign * fixture.GAMMA[first] + right_sign * fixture.GAMMA[second]
            equal(coefficient.H * coefficient, 3 * sp.eye(4) - 2 * hermitian)
            equal(hermitian * hermitian, 2 * sp.eye(4))
            assert sp.trace(hermitian) == 0
            clifford_norm_checks += 1
    assert clifford_norm_checks == 24
    assert 6 * (1 + sp.Rational(1, 4) + sp.Rational(1, 4)) == 9
    assert sp.Rational(9, 2) + 3 * sp.Rational(3, 2) == 9
    assert 2 < sp.Rational(3, 2) ** 2
    assert sp.Rational(6 ** 2, 2) == 18

    cases = []
    closed_data = None
    for open_time in (False, True):
        shifts = tuple(fixture.shift_matrix(direction, open_time=open_time)
                       for direction in range(4))
        wilson = tuple(identity - (shift + shift.H) / 2 for shift in shifts)
        derivative = tuple((shift - shift.H) / 2 for shift in shifts)
        dirac_zero = sum(wilson, empty) + sum(
            (gamma[direction] * derivative[direction] for direction in range(4)), empty)
        equal(dirac_zero, fixture.wilson(open_time) - fixture.MASS * identity)
        dirac_negative = dirac_zero + mass * identity
        dirac_positive = dirac_zero + partner * identity
        dirac_minus_one = dirac_zero - identity
        equal(dirac_negative.H * dirac_negative,
              (1 + mass) ** 2 * dirac_positive.H * dirac_positive
              - mass * (mass + 2) * (dirac_minus_one.H * dirac_minus_one - identity))
        equal((1 + mass) ** 2 * dirac_positive.H * dirac_positive,
              mass ** 2 * identity - 2 * mass * (1 + mass) * sum(wilson, empty)
              + (1 + mass) ** 2 * dirac_zero.H * dirac_zero)

        positive_sum = empty.copy()
        wilson_error_sum = empty.copy()
        clifford_sum = empty.copy()
        boundary_spatial_sum = empty.copy()
        oriented_count = 0
        nonzero_oriented = 0
        for first, second in combinations(range(4), 2):
            left = shifts[first] - identity
            right = shifts[second] - identity
            positive = (left.H * wilson[second] * left
                        + right.H * wilson[first] * right) / 2
            wilson_error = (
                left.H * commutator(shifts[first], wilson[second])
                + commutator(wilson[second], shifts[first].H) * left
                + right.H * commutator(shifts[second], wilson[first])
                + commutator(wilson[first], shifts[second].H) * right
            ) / 4
            boundary_spatial = empty
            if open_time and first == 0:
                missing_boundary = identity - shifts[0].H * shifts[0]
                equal(commutator(missing_boundary, wilson[second]), empty)
                boundary_spatial = missing_boundary * wilson[second] / 2
            equal(wilson[first] * wilson[second] + wilson[second] * wilson[first],
                  positive + wilson_error + boundary_spatial)
            direct_clifford = (
                -gamma[first] * gamma[second] * commutator(derivative[first], derivative[second])
                + gamma[second] * commutator(wilson[first], derivative[second])
                + gamma[first] * commutator(wilson[second], derivative[first])
            )
            expanded_clifford = empty.copy()
            for left_sign, right_sign in product((-1, 1), repeat=2):
                left_shift = shifts[first] if left_sign == 1 else shifts[first].H
                right_shift = shifts[second] if right_sign == 1 else shifts[second].H
                oriented = commutator(left_shift, right_shift)
                if not zero(oriented):
                    nonzero_oriented += 1
                if not open_time:
                    equal(oriented, (left_shift * right_shift * left_shift.H * right_shift.H
                                     - identity) * right_shift * left_shift)
                coefficient = (left_sign * gamma[first] - right_sign * gamma[second]
                               - left_sign * right_sign * gamma[first] * gamma[second])
                expanded_clifford += coefficient * oriented / 4
                oriented_count += 1
            equal(direct_clifford, expanded_clifford)
            positive_sum += positive
            wilson_error_sum += wilson_error
            clifford_sum += direct_clifford
            boundary_spatial_sum += boundary_spatial

        boundary_temporal = empty.copy()
        if open_time:
            shift = shifts[0]
            equal(wilson[0], (shift - identity).H * (shift - identity) / 2
                  + (identity - shift.H * shift) / 2)
            equal(wilson[0] * wilson[0] - derivative[0] * derivative[0],
                  2 * wilson[0] - identity + (shift * shift.H + shift.H * shift) / 2)
            equal(commutator(wilson[0], derivative[0]),
                  (shift * shift.H - shift.H * shift) / 2)
            temporal_hop = ((identity - gamma[0]) * shift
                            + (identity + gamma[0]) * shift.H) / 2
            boundary_temporal = -(
                (identity + gamma[0]) * (identity - shift * shift.H)
                + (identity - gamma[0]) * (identity - shift.H * shift)
            ) / 2
            equal(temporal_hop.H * temporal_hop - identity, boundary_temporal)
            require_nonzero(boundary_temporal)
            require_nonzero(boundary_spatial_sum)
            require_nonzero(boundary_temporal + boundary_spatial_sum)
        else:
            for shift in shifts:
                equal(shift.H * shift, identity)
                equal(shift * shift.H, identity)

        equal(dirac_minus_one.H * dirac_minus_one - identity,
              positive_sum + wilson_error_sum + clifford_sum
              + boundary_spatial_sum + boundary_temporal)
        require_nonzero(wilson_error_sum + clifford_sum)
        assert oriented_count == 24
        assert nonzero_oriented == 24
        cases.append({
            "open_time": open_time,
            "complete_coordinates": size,
            "sites": len(fixture.SITES),
            "spinor_positions_per_site": 4,
            "adjoint_colors_per_site": 3,
            "oriented_commutators_checked": oriented_count,
            "nonzero_oriented_commutators": nonzero_oriented,
            "boundary_temporal_defect_retained": open_time,
            "boundary_spatial_completion_retained": open_time,
            "omitting_boundary_terms_fails": open_time,
        })
        if not open_time:
            closed_data = (shifts, dirac_zero, dirac_minus_one)

    # A second complete link history: reverse the three spatial shifts only.
    # Each new spatial link is the inverse old link at the previous site.
    # Keep the original temporal shift and its AP seam exactly unchanged:
    # reversing that shift on a two-site circle would change its seam convention.
    shifts, first_zero, first_minus_one = closed_data
    second_shifts = (shifts[0],) + tuple(shift.H for shift in shifts[1:])
    second_zero = sum((identity - (shift + shift.H) / 2 for shift in second_shifts), empty)
    second_zero += sum((gamma[direction] * (second_shifts[direction]
                        - second_shifts[direction].H) / 2 for direction in range(4)), empty)
    second_minus_one = second_zero - identity
    require_nonzero(first_zero - second_zero)
    equal((first_zero + mass * identity).H * (second_zero + mass * identity),
          (1 + mass) ** 2 * (first_zero + partner * identity).H
          * (second_zero + partner * identity)
          - mass * (mass + 2) * (first_minus_one.H * second_minus_one - identity))
    mismatch = first_minus_one - second_minus_one
    equal((first_minus_one.H * second_minus_one + second_minus_one.H * first_minus_one) / 2
          - identity,
          (first_minus_one.H * first_minus_one + second_minus_one.H * second_minus_one) / 2
          - identity - mismatch.H * mismatch / 2)
    require_nonzero(mismatch.H * mismatch)

    return {
        "status": "passed",
        "reciprocal_mass": str(partner),
        "negative_mass": str(mass),
        "complete_clifford_coefficient_checks": clifford_norm_checks,
        "curvature_penalty_at_negative_cap": str(18 * (mass + 2) ** 2),
        "retained_norm_gap_at_negative_cap": str(mass ** 2 / 2),
        "cases": cases,
        "independent_history_identity": "passed",
        "independent_history_mismatch_nonzero": True,
        "physical_integral_or_frequency_claim": False,
    }


def cofactor_group(fixture):
    mass = sp.Symbol("m", real=True)
    identity = sp.eye(12)
    links = tuple(fixture.quaternion_matrix(q) for q in fixture.QUATERNIONS)
    adjoint_links = tuple(fixture.exact(sp.Matrix(3, 3, lambda a, b:
        -2 * sp.trace(fixture.GENERATORS[a] * link * fixture.GENERATORS[b] * link.H)
    )) for link in links)
    shifts = tuple(sp.kronecker_product(sp.eye(4), (-1 if direction == 0 else 1) * adjoint_links[direction])
                   for direction in range(4))
    gamma = tuple(sp.kronecker_product(matrix, sp.eye(3)) for matrix in fixture.GAMMA)
    dirac = (mass + 4) * identity - sum((
        ((identity - gamma[direction]) * shifts[direction]
         + (identity + gamma[direction]) * shifts[direction].H) / 2
        for direction in range(4)), sp.zeros(12))
    charge = sp.kronecker_product(fixture.GAMMA[0] * fixture.GAMMA[2], sp.eye(3))
    equal(charge.T, -charge)
    equal(charge.H * charge, identity)
    majorana = fixture.exact(charge * dirac)
    equal(majorana.T, -majorana)

    def complete_constant_clover(first, second):
        left, right = links[first], links[second]
        leaves = (left * right * left.H * right.H,
                  right * left.H * right.H * left,
                  left.H * right.H * left * right,
                  right.H * left * right * left.H)
        field = fixture.exact(sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8)
        equal(field.H, -field)
        assert sp.expand(sp.trace(field)) == 0
        require_nonzero(field)
        return tuple(sp.expand(-2 * sp.trace(generator * field))
                     for generator in fixture.GENERATORS)

    curvature = {(first, second): complete_constant_clover(first, second)
                 for first, second in combinations(range(4), 2)}
    source = sp.zeros(4, 12)
    for first, second in combinations(range(4), 2):
        full_spin = fixture.GAMMA[first] * fixture.GAMMA[second]
        for output in range(4):
            for spin_input in range(4):
                for color in range(3):
                    source[output, 3 * spin_input + color] += (
                        full_spin[output, spin_input] * curvature[first, second][color])
    source = fixture.exact(source)
    for output in range(4):
        require_nonzero(source[output:output + 1, :])
    assert source.rank() == 4

    polynomial_entries = {
        (row, column): sp.Poly(majorana[row, column], mass, domain=sp.QQ_I)
        for row in range(12) for column in range(row + 1, 12)
    }
    one = sp.Poly(1, mass, domain=sp.QQ_I)
    nothing = sp.Poly(0, mass, domain=sp.QQ_I)

    @lru_cache(maxsize=None)
    def pfaffian(indices):
        if not indices:
            return one
        total = nothing
        first = indices[0]
        for position in range(1, len(indices)):
            second = indices[position]
            remaining = indices[1:position] + indices[position + 1:]
            total += (-1) ** (position + 1) * polynomial_entries[first, second] * pfaffian(remaining)
        return total

    def constant_pfaffian(matrix):
        if matrix.rows == 0:
            return sp.Integer(1)
        return sp.expand(sum(((-1) ** (column + 1) * matrix[0, column]
            * constant_pfaffian(matrix.extract(
                [index for index in range(1, matrix.rows) if index != column],
                [index for index in range(1, matrix.rows) if index != column]))
            for column in range(1, matrix.cols)), sp.Integer(0)))

    indices = tuple(range(12))
    full_pfaffian = pfaffian(indices)
    assert full_pfaffian.degree() == 6
    charge_pfaffian = constant_pfaffian(charge)
    assert charge_pfaffian in (-1, 1)
    cofactor = sp.zeros(12)
    maximal_cofactor_degree = 0
    for row, column in combinations(range(12), 2):
        remaining = tuple(index for index in indices if index not in (row, column))
        polynomial = (-1) ** (row + column) * pfaffian(remaining)
        if not polynomial.is_zero:
            maximal_cofactor_degree = max(maximal_cofactor_degree, polynomial.degree())
        cofactor[row, column] = polynomial.as_expr()
        cofactor[column, row] = -cofactor[row, column]
    equal(majorana * cofactor, full_pfaffian.as_expr() * identity)
    equal(cofactor * majorana, full_pfaffian.as_expr() * identity)
    assert maximal_cofactor_degree == 5
    sewn = cofactor * source.T / charge_pfaffian
    equal(dirac * sewn, full_pfaffian.as_expr() / charge_pfaffian * charge.H * source.T)
    assert sewn.shape == (12, 4)
    for output in range(4):
        require_nonzero(sewn[:, output:output + 1])
    return {
        "status": "passed",
        "complete_majorana_coordinates": 12,
        "source_outputs": 4,
        "source_rank": 4,
        "retained_clover_planes": 6,
        "retained_leaves_per_plane": 4,
        "antiperiodic_temporal_sign": True,
        "full_pfaffian_degree": full_pfaffian.degree(),
        "maximal_two_gluino_cofactor_degree": maximal_cofactor_degree,
        "entire_mass_polynomial_identity": True,
        "source_columns_checked": 4,
        "singular_strata_require_no_inverse": True,
        "pfaffian_normalization": str(charge_pfaffian),
        "physical_required_cutoff_witness": False,
        "four_or_six_gluino_minor_estimate_claim": False,
    }


def main():
    assert digest(FIXTURE) == FIXTURE_SHA256
    assert blob(FIXTURE) == FIXTURE_BLOB
    spec = importlib.util.spec_from_file_location("inherited_complete_wilson_fixture", FIXTURE)
    fixture = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixture)
    first = full_square_group(fixture)
    second = cofactor_group(fixture)
    result = {
        "status": "passed",
        "research_input": RESEARCH_INPUT,
        "primary_group_count": 2,
        "primary_groups": {
            "complete_thermal_and_open_wilson_square": first,
            "complete_majorana_source_polynomial": second,
        },
        "input_dependencies": [{
            "path": str(FIXTURE.relative_to(ISSUE_ROOT)),
            "sha256": FIXTURE_SHA256,
            "git_blob": FIXTURE_BLOB,
        }],
        "proof_note": {"file": NOTE.name, "sha256": digest(NOTE), "git_blob": blob(NOTE)},
        "verifier": {"file": Path(__file__).name, "sha256": digest(Path(__file__))},
        "scope": {
            "interacting_haar_integral_evaluated": False,
            "negative_endpoint_sign_established": False,
            "negative_physical_frequency_limit_established": False,
            "admissible_residual_sequence_established": False,
            "canonical_half_cylinder_sewing_established": False,
            "score_delta": "0",
        },
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
