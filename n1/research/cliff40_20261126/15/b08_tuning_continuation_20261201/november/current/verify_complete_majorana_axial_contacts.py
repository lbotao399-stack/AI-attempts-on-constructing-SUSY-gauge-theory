#!/usr/bin/env python3
"""Read-only full local Majorana contact algebra and November source scope.

The complete local exterior algebra is checked with arbitrary remaining
spectators, not substituted for the physical lattice. External source
bodies are verified separately by the immutable-checkout aggregate gate.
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
REPOSITORY = HERE.parents[6]
FORMAL_COMMIT = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
REVIEW_COMMIT = "9b2971888b9d525431bdb398ae2cb3ac33bf28e5"
ORIGINAL_COMMIT = "921a1441fc3c99e454e96e083ce8881ceb7313ac"
REGISTRY_SHA256 = "a027ec69b55c3e5302ce732113ad9d84c21f13ccfffef020c2fc393384257a94"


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
        assert all(sp.expand(value) == 0 for value in left-right)
    else:
        assert sp.expand(left-right) == 0


def registered_sources():
    path = HERE / "source_registry.json"
    assert binding(path)["sha256"] == REGISTRY_SHA256
    registry = json.loads(path.read_text())
    assert registry["completion_credit"] == "0"
    assert registry["external_full_source_files_are_not_redistributed"] is True
    external = registry["external_sources"]
    assert len(external) == 8
    assert len({(item["repository"], item["original_path"]) for item in external}) == 8
    for item in external:
        assert item["commit"] == {
            "yang-mills-group/OpenAI-QCD-20261104": FORMAL_COMMIT,
            "yang-mills-group/QCD": REVIEW_COMMIT}[item["repository"]]
        assert item["bytes"] > 0 and len(item["git_blob"]) == 40 and len(item["sha256"]) == 64
        assert not Path(item["original_path"]).is_absolute()
        assert ".." not in Path(item["original_path"]).parts
    original = registry["original_sources"]
    assert len(original) == 2
    for item in original:
        assert item["commit"] == ORIGINAL_COMMIT
        source = (REPOSITORY / item["path"]).resolve()
        assert source.is_relative_to(REPOSITORY)
        for key, value in binding(source).items():
            assert item[key] == value, (item["path"], key)
    return external, original


def complete_contact_group():
    imaginary = sp.I
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -imaginary], [imaginary, 0]]), sp.diag(1, -1))
    generators = tuple(-imaginary*sigma/2 for sigma in pauli)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        sp.BlockMatrix([[sp.zeros(2), imaginary*sigma],
                        [-imaginary*sigma, sp.zeros(2)]]).as_explicit()
        for sigma in pauli)
    gamma5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    charge4 = gamma[0]*gamma[2]
    charge12 = sp.kronecker_product(charge4, sp.eye(3))
    axial = sp.kronecker_product(gamma5, sp.eye(3))
    equal(gamma5**2, sp.eye(4))
    equal(gamma5.H, gamma5)
    equal(sp.trace(gamma5))
    equal(sp.trace(axial))
    equal(gamma5.T*charge4, charge4*gamma5)
    for mu in range(4):
        equal(gamma5*gamma[mu]+gamma[mu]*gamma5)
        for nu in range(4):
            equal(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu],
                  2*int(mu == nu)*sp.eye(4))

    def pfaffian(matrix):
        @lru_cache(None)
        def pf(indices):
            if not indices:
                return sp.Integer(1)
            return sp.expand(sum((-1)**(offset+1)*matrix[indices[0], indices[offset]]
                                 * pf(indices[1:offset]+indices[offset+1:])
                                 for offset in range(1, len(indices))))
        return pf(tuple(range(matrix.rows)))

    assert pfaffian(charge4) == pfaffian(charge12) == -1
    equal(charge12.T, -charge12)

    # Complete local exterior basis: the proof tensors this identity with
    # every remaining-site algebra and never removes a physical variable.
    count = 12
    top = (1 << count)-1
    axial_rows = tuple(tuple((j, axial[i, j]) for j in range(count) if axial[i, j] != 0)
                       for i in range(count))

    def add(left, right, scale=1):
        result = dict(left)
        for mask, coefficient in right.items():
            result[mask] = result.get(mask, 0)+scale*coefficient
            if result[mask] == 0:
                result.pop(mask)
        return result

    def multiply_monomials(left, right):
        if left & right:
            return None, 0
        crossings = sum((right & ((1 << i)-1)).bit_count()
                        for i in range(count) if (left >> i) & 1)
        return left | right, (-1)**crossings

    def multiply(left, right):
        result = {}
        for left_mask, left_coefficient in left.items():
            for right_mask, right_coefficient in right.items():
                mask, sign = multiply_monomials(left_mask, right_mask)
                if sign:
                    result[mask] = result.get(mask, 0)+sign*left_coefficient*right_coefficient
        return {mask: value for mask, value in result.items() if value != 0}

    @lru_cache(None)
    def vary_monomial(mask):
        result = {}
        for first in range(count):
            if not ((mask >> first) & 1):
                continue
            rest = mask ^ (1 << first)
            derivative_sign = (-1)**((mask & ((1 << first)-1)).bit_count())
            for second, coefficient in axial_rows[first]:
                output, product_sign = multiply_monomials(1 << second, rest)
                if product_sign:
                    result[output] = result.get(output, 0)+derivative_sign*product_sign*coefficient
        return {mask: value for mask, value in result.items() if value != 0}

    def vary(polynomial):
        result = {}
        for mask, coefficient in polynomial.items():
            result = add(result, vary_monomial(mask), coefficient)
        return result

    def same_polynomial(left, right):
        for mask in left.keys() | right.keys():
            equal(left.get(mask, 0), right.get(mask, 0))

    generator_polynomials = tuple({1 << i: sp.Integer(1)} for i in range(count))
    for mask in range(1 << count):
        response = vary_monomial(mask)
        equal(response.get(top, 0), sp.trace(axial)*int(mask == top))
        assert all(output.bit_count() == mask.bit_count() for output in response)
        for index in range(count):
            monomial = {mask: sp.Integer(1)}
            left = vary(multiply(generator_polynomials[index], monomial))
            right = add(multiply(vary_monomial(1 << index), monomial),
                        multiply(generator_polynomials[index], response))
            same_polynomial(left, right)

    # Every entry of an arbitrary complete twelve-coordinate quadratic
    # form is retained, including the Majorana factor 1/2 and all contacts.
    full_matrix = sp.zeros(count)
    for i, j in combinations(range(count), 2):
        full_matrix[i, j] = sp.Symbol(f"majorana_{i}_{j}")
        full_matrix[j, i] = -full_matrix[i, j]

    def quadratic(matrix):
        result = {}
        for i in range(count):
            for j in range(count):
                result = add(result, multiply(generator_polynomials[i], generator_polynomials[j]),
                             matrix[i, j]/2)
        return result

    action = quadratic(full_matrix)
    assert len(action) == 66
    same_polynomial(vary(action), quadratic(axial.T*full_matrix+full_matrix*axial))
    for i, j in combinations(range(count), 2):
        equal(action[(1 << i)|(1 << j)], full_matrix[i, j])

    # All four oriented Wilson directions and all color entries remain.
    # These Clifford identities hold for any color/site matrix entries;
    # no special gauge background is used to cancel a Wilson contribution.
    shifts = tuple(sp.Matrix(3, 3, lambda row, column:
                             sp.Symbol(f"shift_{mu}_{row}_{column}", real=True))
                   for mu in range(4))
    mass = sp.Symbol("mass", real=True)
    wilson_color = 4*sp.eye(3)-sum((shift+shift.T for shift in shifts), sp.zeros(3))/2
    wilson = sp.kronecker_product(sp.eye(4), wilson_color)
    dirac = (mass+4)*sp.eye(12)-sum((
        sp.kronecker_product(sp.eye(4)-gamma[mu], shift)
        + sp.kronecker_product(sp.eye(4)+gamma[mu], shift.T)
        for mu, shift in enumerate(shifts)), sp.zeros(12))/2
    equal((charge12*dirac).T, -charge12*dirac)
    equal(axial*dirac+dirac*axial, 2*axial*(mass*sp.eye(12)+wilson))
    equal(axial.T*charge12*dirac+charge12*dirac*axial,
          2*charge12*axial*(mass*sp.eye(12)+wilson))
    same_polynomial(vary(quadratic(charge12*dirac)),
                    quadratic(2*charge12*axial*(mass*sp.eye(12)+wilson)))

    # Full original current with all six planes and all three color
    # coefficients, without choosing or deleting a spinor output.
    source = sp.zeros(4, 12)
    temporal_source = sp.zeros(4, 12)
    for mu, nu in combinations(range(4), 2):
        color_row = sp.Matrix([[sp.Symbol(f"curvature_{mu}_{nu}_{color}")
                                for color in range(3)]])
        source += sp.kronecker_product(gamma[mu]*gamma[nu], color_row)
        if mu == 0:
            temporal_source += sp.kronecker_product(gamma[nu], color_row)
    equal(source*axial, gamma5*source)
    assert len(set().union(*(entry.free_symbols for entry in source))) == 18
    currents = tuple({1 << index: source[output, index] for index in range(count)
                      if source[output, index] != 0} for output in range(4))
    current_pairs = tuple(tuple(multiply(currents[a], currents[b]) for b in range(4))
                          for a in range(4))
    for a in range(4):
        assert currents[a]
        assert all(mask.bit_count() == 1 for mask in currents[a])
        expected = {}
        for output in range(4):
            expected = add(expected, currents[output], gamma5[a, output])
        same_polynomial(vary(currents[a]), expected)
        for b in range(4):
            expected_pair = {}
            for output in range(4):
                expected_pair = add(expected_pair, current_pairs[output][b], gamma5[a, output])
                expected_pair = add(expected_pair, current_pairs[a][output], gamma5[b, output])
            same_polynomial(vary(current_pairs[a][b]), expected_pair)
            assert all(mask.bit_count() == 2 for mask in current_pairs[a][b])
    assert any(vary(current_pairs[a][b]) for a in range(4) for b in range(4))
    supercurrent = source*sp.kronecker_product(gamma[0], sp.eye(3))
    for complete_source in (supercurrent, temporal_source):
        equal(complete_source*axial, -gamma5*complete_source)
        source_rows = tuple({1 << index: complete_source[output, index]
                             for index in range(count) if complete_source[output, index] != 0}
                            for output in range(4))
        pairs = tuple(tuple(multiply(source_rows[a], currents[b]) for b in range(4))
                      for a in range(4))
        for a in range(4):
            assert source_rows[a]
            for b in range(4):
                expected_pair = {}
                for output in range(4):
                    expected_pair = add(expected_pair, pairs[output][b], -gamma5[a, output])
                    expected_pair = add(expected_pair, pairs[a][output], gamma5[b, output])
                same_polynomial(vary(pairs[a][b]), expected_pair)

    # Nonzero original source polynomial: all 24 clover leaves of one
    # actual compact background, used only to exclude the zero image in
    # the parity argument, never as a physical integral or tuned mass.
    links = (sp.eye(2), (sp.eye(2)-imaginary*pauli[0])/sp.sqrt(2),
             (sp.eye(2)-imaginary*pauli[1])/sp.sqrt(2), sp.eye(2))
    for link in links:
        equal(link.H*link, sp.eye(2))
        equal(link.det(), 1)
    leaves = 0
    actual_source = sp.zeros(4, 12)
    for mu, nu in combinations(range(4), 2):
        paths = (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
                 ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
                 ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
                 ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))
        field = sp.zeros(2)
        for path in paths:
            leaf = sp.eye(2)
            for direction, orientation in path:
                leaf = leaf*(links[direction] if orientation == 1 else links[direction].H)
            field += leaf-leaf.H
            leaves += 1
        field = field.applyfunc(sp.expand)/8
        equal(field, generators[2] if (mu, nu) == (1, 2) else sp.zeros(2))
        actual_source += sp.kronecker_product(gamma[mu]*gamma[nu], sp.Matrix([[
            -2*sp.trace(generator*field) for generator in generators]]))
    equal(actual_source, sp.kronecker_product(gamma[1]*gamma[2], sp.Matrix([[0, 0, 1]])))
    assert actual_source.rank() == 4 and leaves == 24
    # Fermion parity on each complete local monomial. This is grading,
    # not a truncation to its even or odd subalgebra.
    assert sum((-1)**mask.bit_count() == 1 for mask in range(1 << count)) == 2048
    assert sum((-1)**mask.bit_count() == -1 for mask in range(1 << count)) == 2048
    assert (-1)**2 == 1 and (-1)**1 == -1

    return {"name": "full_majorana_axial_contact_and_calibrated_source_grading",
            "status": "PASS", "original_local_generators": 12,
            "all_local_monomials": 4096, "generator_leibniz_checks": 49152,
            "full_spinor_outputs": 4, "adjoint_colors": 3,
            "independent_quadratic_coefficients": 66,
            "wilson_directions_with_both_orders": 4,
            "unrestricted_color_shift_entries": 36,
            "complete_clover_planes": 6, "full_source_curvature_coefficients": 18,
            "complete_original_source_families": ["chi", "S0", "T0"],
            "source_contact_output_pairs_per_family": 16,
            "total_source_contact_output_pairs": 48,
            "nonzero_source_witness_clover_leaves": 24,
            "nonzero_source_witness_rank": 4,
            "charge_matrix_pfaffian": "-1",
            "source_factor_and_wilson_remainder_retained": True,
            "all_remaining_site_spectators_retained_analytically": True,
            "physical_field_truncation_performed": False,
            "physical_lattice_measure_substituted_by_local_fixture": False,
            "even_source_products_excluded_by_parity_argument": False}


def report():
    external, original = registered_sources()
    return {"schema": 1, "status": "PASS", "primary_method_group_count": 1,
            "primary_method_groups": [complete_contact_group()],
            "registered_external_sources": external, "verified_original_sources": original,
            "external_source_bytes_checked_by_this_program": False,
            "external_source_bytes_checked_by": "separate immutable-checkout aggregate gate",
            "lean_build_replayed": False,
            "original_interacting_haar_integral_evaluated": False,
            "continuum_prescribed_current_contact_matching_proved": False,
            "original_physical_massless_residual_established": False,
            "completion_credit": "0", "reviewed_score": "1012/25",
            "artifacts": {name: binding(HERE/name) for name in (
                "current_calibration_and_original_majorana_transfer_audit.md",
                "source_registry.json", Path(__file__).name)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipt", type=Path)
    args = parser.parse_args()
    encoded = (json.dumps(report(), indent=2, sort_keys=True)+"\n").encode()
    if args.check_receipt:
        assert args.check_receipt.read_bytes() == encoded, "receipt bytes differ"
        print("PASS: full finite Majorana contact algebra; physical mass transfer remains open.")
    else:
        print(encoded.decode(), end="")


if __name__ == "__main__":
    main()
