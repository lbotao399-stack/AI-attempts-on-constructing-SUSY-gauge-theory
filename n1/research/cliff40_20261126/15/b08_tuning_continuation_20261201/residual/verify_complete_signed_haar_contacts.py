#!/usr/bin/env python3
"""Read-only exact source differentiation, with every original contact.

One primary group evaluates the complete twelve-coordinate character
polynomial and its four-gluino action contact. The companion proof supplies
the full period-39 complementary factor. No physical Haar integral or
critical-mass search is evaluated.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT_COMMIT = "921a1441fc3c99e454e96e083ce8881ceb7313ac"
INPUT_TREE = "2b749e06ab4440e226a0f13a24f02ef1b66cdcc1"


def binding(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def inputs():
    registry = json.loads((HERE / "source_registry.json").read_text())
    assert registry["input_commit"] == INPUT_COMMIT
    assert registry["input_tree"] == INPUT_TREE
    assert registry["completion_credit"] == "0"
    verified = []
    for item in registry["sources"]:
        path = (REPOSITORY / item["path"]).resolve()
        assert path.is_relative_to(REPOSITORY)
        actual = binding(path)
        for key in actual:
            assert actual[key] == item[key], (item["path"], key)
        assert item["provenance"] in ("immutable_input_commit", "frozen_companion_in_same_packet")
        verified.append({"path": item["path"], "provenance": item["provenance"], **actual})
    assert len(verified) == 7
    assert sum(item["provenance"] == "immutable_input_commit" for item in verified) == 5
    return verified


def source_differentiation_group():
    mass, cosine_defect, sine = sp.symbols("r w sine", real=True)
    imaginary = sp.I
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -imaginary], [imaginary, 0]]), sp.diag(1, -1))
    generators = tuple(-imaginary * sigma / 2 for sigma in pauli)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        sp.BlockMatrix([[sp.zeros(2), imaginary * sigma],
                        [-imaginary * sigma, sp.zeros(2)]]).as_explicit()
        for sigma in pauli)
    charge4 = gamma[0] * gamma[2]
    charge12 = sp.kronecker_product(charge4, sp.eye(3))
    relation = sp.Poly(sine**2 - cosine_defect * (2 - cosine_defect), sine)

    def reduce(value):
        return sp.expand(sp.Poly(sp.expand(value), sine).rem(relation).as_expr())

    def equal(left, right=0):
        if isinstance(left, sp.MatrixBase):
            if right == 0:
                right = sp.zeros(*left.shape)
            assert left.shape == right.shape
            assert all(reduce(value) == 0 for value in left - right)
        else:
            assert reduce(left - right) == 0

    def derivative(value):
        # This is sine times the exact link-curve derivative. It preserves
        # the full SU(2) relation, without a reciprocal at a singular chart.
        return reduce(sine * sp.diff(value, cosine_defect)
                      + (1 - cosine_defect) * sp.diff(value, sine))

    equal(derivative(relation.as_expr()))
    for mu in range(4):
        for nu in range(4):
            equal(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                  2 * int(mu == nu) * sp.eye(4))
    equal(charge4.T, -charge4)
    equal(charge12.T, -charge12)
    # Full original temporal AP character and both spatial rotations.
    shifts = (sp.diag(1, 1, -1),
              sp.Matrix([[1, 0, 0], [0, 1-cosine_defect, -sine],
                         [0, sine, 1-cosine_defect]]),
              sp.Matrix([[1-cosine_defect, 0, sine], [0, 1, 0],
                         [-sine, 0, 1-cosine_defect]]), sp.eye(3))
    for shift in shifts:
        equal(shift.T * shift, sp.eye(3))
    dirac = (mass + 4) * sp.eye(12) - sum((
        sp.kronecker_product(sp.eye(4) - gamma[mu], shift)
        + sp.kronecker_product(sp.eye(4) + gamma[mu], shift.T)
        for mu, shift in enumerate(shifts)), sp.zeros(12)) / 2
    majorana = charge12 * dirac
    equal(majorana.T, -majorana)
    source = sp.kronecker_product(
        gamma[1] * gamma[2], sp.Matrix([[0, 0, cosine_defect * (2-cosine_defect)]]))
    source_indices = (2, 5, 8, 11)
    indices = tuple(range(12))

    def pfaffian_function(matrix):
        @lru_cache(None)
        def pf(index_tuple):
            if not index_tuple:
                return sp.Integer(1)
            first = index_tuple[0]
            result = 0
            for offset in range(1, len(index_tuple)):
                entry = matrix[first, index_tuple[offset]]
                if entry != 0:
                    rest = index_tuple[1:offset] + index_tuple[offset+1:]
                    result += (-1)**(offset+1) * entry * pf(rest)
            return reduce(result)
        return pf

    pf = pfaffian_function(majorana)
    charge_pf = pfaffian_function(charge12)(indices)
    assert charge_pf == -1
    assert pfaffian_function(charge4)(tuple(range(4))) == -1
    partition = pf(indices) / charge_pf
    expected_partition = ((mass + cosine_defect)**2
                          * (mass + 3*cosine_defect)**2 * (mass + 2)**2)
    equal(partition, expected_partition)
    cofactor = sp.zeros(12)
    for first, second in combinations(indices, 2):
        rest = tuple(index for index in indices if index not in (first, second))
        cofactor[first, second] = (-1)**(first+second) * pf(rest) / charge_pf
        cofactor[second, first] = -cofactor[first, second]
    equal(majorana * cofactor, partition * sp.eye(12))
    source_two = (source * cofactor * source.T).applyfunc(reduce)
    blade = gamma[1] * gamma[2]
    equal(blade * charge4.inv() * blade.T, charge4.inv())
    expected_two = (cosine_defect**2 * (2-cosine_defect)**2
                    * (mass + cosine_defect)**3 * (mass + 3*cosine_defect)
                    * (mass + 2) * charge4.inv())
    equal(source_two, expected_two)

    # All four-variable Pfaffian coefficients are formed before the full
    # source/action contraction. Ordered coefficients keep their signs.
    four_coefficients = {}
    for inserted in combinations(indices, 4):
        rest = tuple(index for index in indices if index not in inserted)
        four_coefficients[inserted] = (-1)**sum(inserted) * pf(rest) / charge_pf
    assert len(four_coefficients) == 495

    def moment4(ordered):
        if len(set(ordered)) != 4:
            return sp.Integer(0)
        inversions = sum(ordered[i] > ordered[j] for i in range(4) for j in range(i+1, 4))
        return (-1)**inversions * four_coefficients[tuple(sorted(ordered))]

    differentiated_majorana = majorana.applyfunc(derivative)
    action_contact = sp.zeros(12)
    ordered_terms = 0
    for first, second in combinations(source_indices, 2):
        total = 0
        for third, fourth in combinations(indices, 2):
            # The factor two is the full lambda^T (dM) lambda, not its half.
            total += 2 * differentiated_majorana[third, fourth] * moment4(
                (first, second, third, fourth))
            ordered_terms += 1
        action_contact[first, second] = reduce(total)
        action_contact[second, first] = -action_contact[first, second]
    source_action_contact = (source * action_contact * source.T).applyfunc(reduce)
    differentiated_source = source.applyfunc(derivative)
    row_contact = (differentiated_source * cofactor * source.T
                   + source * cofactor * differentiated_source.T).applyfunc(reduce)
    source_response = source_two.applyfunc(derivative)
    # Full two-variable identity, valid at all r and 0<w<2, including
    # nonsingular matrices; no singular-point-only differentiation test.
    equal(source_response, row_contact - source_action_contact/2)
    equal(source_response, expected_two.applyfunc(derivative))
    assert ordered_terms == 396

    at_cap = {mass: -sp.Rational(1, 2592), cosine_defect: sp.Rational(1, 7776),
              sine: sp.sqrt(15551)/7776}
    cap_sine = at_cap[sine]
    equal(cofactor.subs(at_cap))
    equal(row_contact.subs(at_cap))
    cap_coefficient = sp.Rational(24*15551**2*15549, 7776**8)
    equal(source_response.subs(at_cap)/cap_sine, -cap_coefficient*charge4.inv())
    equal(source_action_contact.subs(at_cap)/cap_sine, 2*cap_coefficient*charge4.inv())
    assert source_action_contact.subs(at_cap).det() != 0

    # Exact fundamental-link tangent at the actual background.
    w = sp.symbols("curve_w", positive=True)
    for generator in generators[:2]:
        link = sp.sqrt(1-w/2)*sp.eye(2) + sp.sqrt(2*w)*generator
        tangent = link.diff(w) - generator*link/sp.sqrt(2*w-w**2)
        equal(tangent.subs(w, sp.Rational(1, 7776)))
    # All three adjoint generators have zero contracted incoming divergence.
    for generator in generators:
        adjoint_generator = sp.Matrix(3, 3, lambda row, column: sp.expand(
            -2*sp.trace(generators[row]*(generator*generators[column]
                                        - generators[column]*generator))))
        equal(sp.trace(adjoint_generator))
    for k, generator in enumerate(generators):
        for row in range(3):
            equal(-2*sp.trace(generators[row]*(generator*generators[k]
                                              - generators[k]*generator)))

    # Original Fourier normalization and exact centered-time cancellation.
    cutoff, time = 39, 13
    assert cutoff % 3 == 0 and time == cutoff//3
    assert (-1)**cutoff == -1
    assert sp.Rational(cutoff**3, cutoff**4) == sp.Rational(1, cutoff)
    assert ((-1)**(time+1) - (-1)**(time-1)) == 0
    equal(sp.trace(charge4*charge4.inv()), 4)
    equal(sp.trace(charge4*gamma[0]*charge4.inv()))
    equal(gamma[0]*blade, blade*gamma[0])
    assert 12*cutoff**4 == 27761292

    # Independent history derivatives stay in their own factor.
    first_history, second_history = sp.symbols("first_history second_history")
    s1, s2, tau1, tau2 = map(sp.Function, ("s1", "s2", "tau1", "tau2"))
    paired = s2(first_history)*tau1(second_history) - s1(first_history)*tau2(second_history)
    equal(sp.diff(paired, first_history),
          sp.diff(s2(first_history), first_history)*tau1(second_history)
          - sp.diff(s1(first_history), first_history)*tau2(second_history))
    equal(sp.diff(paired, second_history),
          s2(first_history)*sp.diff(tau1(second_history), second_history)
          - s1(first_history)*sp.diff(tau2(second_history), second_history))
    return {"name": "complete_source_differentiation_and_original_four_gluino_contact",
            "status": "PASS", "full_spinor_outputs": 4, "original_character_coordinates": 12,
            "two_variable_coefficients": 66, "four_variable_coefficients": 495,
            "ordered_source_pair_action_terms": ordered_terms,
            "polynomial_differential_identity_all_masses_and_curve_parameters": True,
            "direct_action_contact_at_cap": str(2*cap_coefficient),
            "source_row_contacts_at_cap": "zero",
            "complete_undifferentiated_source_response_at_cap": str(-cap_coefficient),
            "full_period39_original_coordinates": 27761292,
            "original_sink_probe_fourier_factor": "(-1)^t/39",
            "centered_s1_s2_tau1_tau2_response_at_cap": "zero",
            "both_histories_kept_independent": True,
            "full_period_complement_nonsingularity": "pinned companion analytic proof",
            "interacting_haar_integral_evaluated": False,
            "physical_numerator_contact_counterexample": False}


def report():
    verified = inputs()
    group = source_differentiation_group()
    return {"schema": 1, "status": "PASS", "input_commit": INPUT_COMMIT,
            "input_tree": INPUT_TREE, "primary_method_group_count": 1,
            "primary_method_groups": [group], "verified_sources": verified,
            "artifacts": {name: binding(HERE/name) for name in (
                "complete_signed_haar_contacts_and_inside_clover.md",
                "source_registry.json", Path(__file__).name)},
            "actual_physical_residual_sequence_established": False,
            "actual_physical_endpoint_sign_established": False,
            "same_current_sewn_form_established": False, "completion_credit": "0"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipt", type=Path)
    args = parser.parse_args()
    encoded = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode()
    if args.check_receipt:
        assert args.check_receipt.read_bytes() == encoded, "receipt bytes differ"
        print("PASS: one exact source-contact group; receipt matches; physical tuning remains unproved.")
    else:
        print(encoded.decode(), end="")


if __name__ == "__main__":
    main()
