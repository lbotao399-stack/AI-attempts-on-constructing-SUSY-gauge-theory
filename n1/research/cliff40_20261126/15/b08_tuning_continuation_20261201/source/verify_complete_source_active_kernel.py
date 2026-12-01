#!/usr/bin/env python3
"""Read-only exact checks for the full-source negative-cap kernel.

Two primary groups check the original full-field construction and the
complete character Pfaffian/source algebra. The proof separately controls
all remaining period-39 characters; no interacting Haar integral is run.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT_COMMIT = "921a1441fc3c99e454e96e083ce8881ceb7313ac"
INPUT_TREE = "2b749e06ab4440e226a0f13a24f02ef1b66cdcc1"
I = sp.I


def binding(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def equal(left, right=0):
    if isinstance(left, sp.MatrixBase):
        if right == 0:
            right = sp.zeros(*left.shape)
        assert left.shape == right.shape
        assert all(sp.cancel(sp.expand(value)) == 0 for value in left - right)
    else:
        assert sp.cancel(sp.expand(left - right)) == 0


def inputs():
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["input_commit"] == INPUT_COMMIT
    assert registry["input_tree"] == INPUT_TREE
    result = []
    for item in registry["sources"]:
        path = (REPOSITORY / item["path"]).resolve()
        assert path.is_relative_to(REPOSITORY)
        actual = binding(path)
        for key in actual:
            assert actual[key] == item[key], (item["path"], key)
        result.append({"path": item["path"], **actual})
    assert len(result) == 4
    return result


def whole_negative_cap_extension(gamma, generators):
    # Fundamental SU(2) cosine/sine parameters, retaining their exact unit
    # relation. Target m=-6 b^2 and 0<b^2<=1/15552 is the entire negative cap.
    cosine, sine = sp.symbols("fundamental_cosine fundamental_sine", real=True)
    reduction = sp.groebner([cosine**2 + sine**2 - 1], cosine, sine, extension=I)

    def reduce(value):
        return reduction.reduce(sp.expand(value))[1]

    def same(left, right=0):
        if isinstance(left, sp.MatrixBase):
            if right == 0:
                right = sp.zeros(*left.shape)
            assert left.shape == right.shape
            assert all(reduce(value) == 0 for value in left - right)
        else:
            assert reduce(left - right) == 0

    links = (2 * generators[2], cosine * sp.eye(2) + 2 * sine * generators[0],
             cosine * sp.eye(2) + 2 * sine * generators[1], sp.eye(2))
    for link in links:
        same(link.H * link, sp.eye(2))
        same(link.det(), 1)
    rotations = tuple(sp.Matrix(3, 3, lambda row, column: reduce(
        -2 * sp.trace(generators[row] * link * generators[column] * link.H)))
        for link in links)
    shifts = (-rotations[0], *rotations[1:])
    mass = -6 * sine**2
    dirac = (mass + 4) * sp.eye(12) - sum((
        sp.kronecker_product(sp.eye(4) - gamma[mu], shift)
        + sp.kronecker_product(sp.eye(4) + gamma[mu], shift.H)
        for mu, shift in enumerate(shifts)), sp.zeros(12)) / 2
    blocks = (cosine * gamma[2], -cosine * gamma[1], 2 * sine * sp.eye(4))
    kernel = sp.Matrix(12, 4, lambda row, column: blocks[row % 3][row // 3, column])
    same(dirac * kernel)
    same(kernel.H * kernel, (2 - mass / 3) * sp.eye(4))
    # The complete minimal-polynomial identity has three distinct roots
    # for every strictly negative mass in the cap; no character is removed.
    same(dirac * (dirac - 2 * mass / 3 * sp.eye(12))
         * (dirac - (mass + 2) * sp.eye(12)))
    same(sp.trace(dirac), 4 * (2 * mass / 3 + mass + 2))
    same(sp.trace(dirac * dirac), 4 * ((2 * mass / 3)**2 + (mass + 2)**2))

    magnetic = sp.zeros(4, 12)
    electric = sp.zeros(4, 12)
    leaves = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            paths = (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                     ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                     ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                     ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))
            field = sp.zeros(2)
            for path in paths:
                leaf = sp.eye(2)
                for direction, orientation in path:
                    leaf = leaf * (links[direction] if orientation == 1 else links[direction].H)
                field += leaf - leaf.H
                leaves += 1
            field = (field / 8).applyfunc(reduce)
            same(field, -mass * (mass + 6) / 9 * generators[2]
                 if (mu, nu) == (1, 2) else sp.zeros(2))
            row = sp.Matrix([[-2 * sp.trace(generator * field) for generator in generators]])
            source = sp.kronecker_product(gamma[mu] * gamma[nu], row)
            if mu == 0:
                electric += source
            else:
                magnetic += source
    assert leaves == 24
    same(electric * kernel)
    same(magnetic * kernel, -mass * (mass + 6) / 9 * 2 * sine * gamma[1] * gamma[2])
    same((magnetic * kernel).H * (magnetic * kernel),
         -2 * mass**3 * (mass + 6)**2 / 243 * sp.eye(4))
    assert sp.Rational(6, 15552) == sp.Rational(1, 2592)
    equal(8 * sp.Rational(1, 2592) / 3, sp.Rational(1, 972))


def full_field_group():
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1))
    generators = tuple(-I * sigma / 2 for sigma in pauli)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        sp.BlockMatrix([[sp.zeros(2), I * sigma],
                        [-I * sigma, sp.zeros(2)]]).as_explicit()
        for sigma in pauli)
    for mu in range(4):
        equal(gamma[mu].H, gamma[mu])
        for nu in range(4):
            equal(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                  2 * int(mu == nu) * sp.eye(4))
    for j in range(3):
        for k in range(3):
            equal(-2 * sp.trace(generators[j] * generators[k]), int(j == k))

    links = (-I * pauli[2],
             (sp.sqrt(15551) * sp.eye(2) - I * pauli[0]) / sp.sqrt(15552),
             (sp.sqrt(15551) * sp.eye(2) - I * pauli[1]) / sp.sqrt(15552),
             sp.eye(2))
    for link in links:
        equal(link.H * link, sp.eye(2))
        equal(link.det(), 1)
    rotations = tuple(sp.Matrix(3, 3, lambda j, k: sp.expand(
        -2 * sp.trace(generators[j] * link * generators[k] * link.H)))
        for link in links)
    for rotation in rotations:
        equal(rotation.T * rotation, sp.eye(3))
        equal(rotation.det(), 1)
    equal(rotations[0], sp.diag(-1, -1, 1))

    # The exact field has character (-1)^x0. This is the actual AP seam
    # for every odd N, not a changed fermion boundary condition.
    odd_index = sp.symbols("odd_index", integer=True, nonnegative=True)
    equal((-sp.Integer(1)) ** (2 * odd_index + 1), -1)
    for cutoff in (39, 45, 51):
        assert cutoff >= 36 and cutoff % 3 == 0 and cutoff % 2 == 1
        for time in range(cutoff):
            phase = (-1) ** time
            forward = (-1) ** ((time + 1) % cutoff) * (-1 if time == cutoff - 1 else 1)
            backward = (-1) ** ((time - 1) % cutoff) * (-1 if time == 0 else 1)
            assert forward == backward == -phase

    curvatures = {}
    leaf_count = 0
    temporal_leaf_nonzero = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            paths = (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                     ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                     ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                     ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))
            field = sp.zeros(2)
            for path in paths:
                leaf = sp.eye(2)
                for direction, orientation in path:
                    leaf = leaf * (links[direction] if orientation == 1 else links[direction].H)
                field += leaf - leaf.H
                leaf_count += 1
                if mu == 0 and sp.expand(leaf - leaf.H) != sp.zeros(2):
                    temporal_leaf_nonzero += 1
            curvatures[mu, nu] = field.applyfunc(sp.expand) / 8
    coefficient = sp.Rational(15551, 7776**2)
    assert len(curvatures) == 6 and leaf_count == 24 and temporal_leaf_nonzero == 8
    for plane, field in curvatures.items():
        equal(field.H, -field)
        equal(sp.trace(field), 0)
        equal(field, coefficient * generators[2] if plane == (1, 2) else sp.zeros(2))

    electric = sp.zeros(4, 12)
    magnetic = sp.zeros(4, 12)
    t0 = sp.zeros(4, 12)
    s0 = sp.zeros(4, 12)
    for (mu, nu), field in curvatures.items():
        row = sp.Matrix([[-2 * sp.trace(generator * field) for generator in generators]])
        source = sp.kronecker_product(gamma[mu] * gamma[nu], row)
        if mu == 0:
            electric += source
            t0 += sp.kronecker_product(gamma[nu], row)
        else:
            magnetic += source
        s0 += sp.kronecker_product(gamma[mu] * gamma[nu] * gamma[0], row)
    current = electric + magnetic
    equal(t0, gamma[0] * electric)
    equal(s0, gamma[0] * current - 2 * t0)

    mass = sp.symbols("m", real=True)
    shifts = (-rotations[0], *rotations[1:])
    dirac = (mass + 4) * sp.eye(12) - sum((
        sp.kronecker_product(sp.eye(4) - gamma[mu], shift)
        + sp.kronecker_product(sp.eye(4) + gamma[mu], shift.H)
        for mu, shift in enumerate(shifts)), sp.zeros(12)) / 2
    embeddings = (sp.sqrt(15551) * gamma[2] / 2,
                  -sp.sqrt(15551) * gamma[1] / 2, sp.eye(4))
    kernel = sp.Matrix(12, 4, lambda row, column: embeddings[row % 3][row // 3, column])
    equal(dirac * kernel, (mass + sp.Rational(1, 2592)) * kernel)
    equal(kernel.H * kernel, sp.Rational(15553, 2) * sp.eye(4))
    equal(electric * kernel)
    equal(t0 * kernel)
    equal(magnetic * kernel, coefficient * gamma[1] * gamma[2])
    equal(current * kernel, coefficient * gamma[1] * gamma[2])
    equal(s0 * kernel, coefficient * gamma[0] * gamma[1] * gamma[2])
    equal((current * kernel).det(), coefficient**4)
    equal((current * kernel).H * (current * kernel), coefficient**2 * sp.eye(4))
    equal(coefficient**2 / sp.Rational(15553, 2),
          sp.Rational(2 * 15551**2, 15553 * 7776**4))
    assert dirac.subs(mass, -sp.Rational(1, 2592)).rank() == 8
    whole_negative_cap_extension(gamma, generators)
    return {"gamma": gamma, "dirac": dirac, "mass": mass, "current": current,
            "coefficient": coefficient, "kernel": kernel,
            "result": {"name": "original_odd_period_full_source_active_kernel",
                       "status": "PASS", "spinor_outputs": 4, "adjoint_colors": 3,
                       "clover_planes": 6, "ordered_leaves": 24,
                       "nonzero_temporal_leaves_before_clover_sum": 8,
                       "original_source_rows": 5, "kernel_rank": 4,
                       "original_ap_seam": True,
                       "whole_original_negative_cap_extension": True,
                       "physical_model_or_source_modified": False}}


def pfaffian_function(matrix):
    @lru_cache(None)
    def pf(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        answer = 0
        for offset in range(1, len(indices)):
            entry = matrix[first, indices[offset]]
            if entry != 0:
                remaining = indices[1:offset] + indices[offset + 1:]
                answer += (-1) ** (offset + 1) * entry * pf(remaining)
        return sp.expand(answer)
    return pf


def full_pfaffian_group(data):
    gamma, dirac, mass = data["gamma"], data["dirac"], data["mass"]
    current, coefficient, kernel = data["current"], data["coefficient"], data["kernel"]
    charge4 = gamma[0] * gamma[2]
    charge = sp.kronecker_product(charge4, sp.eye(3))
    equal(charge.T, -charge)
    equal(charge.H * charge, sp.eye(12))
    majorana = charge * dirac
    equal(majorana.T, -majorana)
    equal(kernel.T * charge * kernel, -sp.Rational(15549, 2) * charge4)
    indices = tuple(range(12))
    pf = pfaffian_function(majorana)
    charge_pf = pfaffian_function(charge)(indices)
    assert charge_pf == -1
    assert pfaffian_function(charge4)(tuple(range(4))) == -1
    normalized_partition = pf(indices) / charge_pf
    expected_partition = ((mass + sp.Rational(1, 7776))**2
                          * (mass + sp.Rational(1, 2592))**2 * (mass + 2)**2)
    equal(normalized_partition, expected_partition)
    equal(dirac.det(method="domain-ge"), expected_partition**2)

    # All original two-variable coefficients, including every source pair.
    cofactor = sp.zeros(12)
    for first in range(12):
        for second in range(first + 1, 12):
            remaining = tuple(index for index in indices if index not in (first, second))
            cofactor[first, second] = (-1) ** (first + second) * pf(remaining) / charge_pf
            cofactor[second, first] = -cofactor[first, second]
    equal(majorana * cofactor, normalized_partition * sp.eye(12))
    equal(cofactor.subs(mass, -sp.Rational(1, 2592)))
    source_two = current * cofactor * current.T
    expected_two = (coefficient**2 * (mass + sp.Rational(1, 7776))**3
                    * (mass + sp.Rational(1, 2592)) * (mass + 2)
                    * gamma[1] * gamma[2] * charge4.inv()
                    * (gamma[1] * gamma[2]).T)
    equal(source_two, expected_two)
    assert sp.diff(expected_partition, mass, 2).subs(mass, -sp.Rational(1, 2592)) != 0
    assert source_two.diff(mass).subs(mass, -sp.Rational(1, 2592)).det() != 0

    source_indices = (2, 5, 8, 11)
    source_submatrix = current[:, source_indices]
    equal(source_submatrix, coefficient * gamma[1] * gamma[2])
    for index in set(indices) - set(source_indices):
        equal(current[:, index])
    complement = tuple(index for index in indices if index not in source_indices)
    source_four = (source_submatrix.det() * (-1)**sum(source_indices)
                   * pf(complement) / charge_pf)
    equal(source_four, -coefficient**4 * (mass + sp.Rational(1, 7776))**4)
    equal(source_four.subs(mass, -sp.Rational(1, 2592)),
          -sp.Rational(16 * 15551**4, 7776**12))

    # Exact phase coverage and the analytic singular-value comparison.
    # These phase grids cover every original character by Cartesian product.
    cutoff = 39
    spatial = tuple(2 * j for j in range(cutoff))
    charged_time = tuple((2 * j + 1 + cutoff) % (2 * cutoff) for j in range(cutoff))
    neutral_time = tuple(2 * j + 1 for j in range(cutoff))
    assert len(set(spatial)) == len(set(charged_time)) == len(set(neutral_time)) == cutoff
    assert [j for j, value in enumerate(spatial) if value % cutoff == 0] == [0]
    assert [j for j, value in enumerate(charged_time) if value % cutoff == 0] == [19]
    assert [j for j, value in enumerate(neutral_time) if value % cutoff == 0] == [19]
    for value in (*spatial, *charged_time, *neutral_time):
        distance = min(value % cutoff, (-value) % cutoff)
        assert distance == 0 or 1 <= distance <= cutoff // 2
    assert sp.Rational(4, 39**2) > sp.Rational(1, 972)
    equal(2 * sp.sqrt(sp.Rational(2, 7776)), 1 / sp.sqrt(972))
    assert 39**4 == 2313441 and 12 * 39**4 == 27761292
    return {"name": "complete_character_pfaffian_saturation_and_period39_coverage",
            "status": "PASS", "character_coordinates": 12,
            "all_two_variable_minors": 66, "four_source_spinor_outputs": 4,
            "partition_zero_order": 2, "two_source_zero_order": 1,
            "four_source_zero_order": 0,
            "four_source_value_at_cap": str(-sp.Rational(16 * 15551**4, 7776**12)),
            "period39_full_characters": 2313441,
            "period39_original_coordinates": 27761292,
            "remaining_character_control": "complete analytic phase grid and operator-norm bound",
            "full_period_matrix_materialized": False,
            "interacting_haar_integral_evaluated": False}


def report():
    verified_inputs = inputs()
    full = full_field_group()
    groups = [full["result"], full_pfaffian_group(full)]
    return {"schema": 1, "status": "PASS", "input_commit": INPUT_COMMIT,
            "input_tree": INPUT_TREE, "primary_method_group_count": 2,
            "primary_method_groups": groups, "verified_sources": verified_inputs,
            "artifacts": {name: binding(HERE / name) for name in
                          ("complete_source_active_negative_kernel.md",
                           "source_registry.json", Path(__file__).name)},
            "negative_physical_numerator_established": False,
            "admissible_critical_or_residual_sequence_established": False,
            "completion_credit": "0"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipt", type=Path)
    args = parser.parse_args()
    encoded = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode()
    if args.check_receipt:
        assert args.check_receipt.read_bytes() == encoded, "receipt bytes differ"
        print("PASS: two exact groups; receipt matches; physical tuning remains unproved.")
    else:
        print(encoded.decode(), end="")


if __name__ == "__main__":
    main()
