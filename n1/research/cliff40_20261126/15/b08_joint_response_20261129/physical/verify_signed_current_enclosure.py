#!/usr/bin/env python3
"""Exact method checks for the full-source physical specialization.

This script evaluates no SU(2) Wilson physical integral, mass endpoint,
or asymptotic family. All symbols below are algebraic proof variables,
not additional physical sources. Every check is exact.
"""
from __future__ import annotations

import hashlib
import json
from collections import defaultdict
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent


def equal(left, right):
    difference = sp.factor(sp.together(left - right))
    if difference != 0:
        raise AssertionError(difference)


def source_hashes():
    registry = json.loads((ROOT / "source_registry.json").read_text())
    if registry["input_commit"] != "3734fd7bf60dbc9dc1726117697a5f45b7d5882e":
        raise AssertionError("wrong immutable input")
    if len(registry["sources"]) != 6:
        raise AssertionError("six complete source suppliers required")
    for entry in registry["sources"]:
        data = (ROOT / entry["local_path"]).read_bytes()
        git_blob = hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest()
        if git_blob != entry["sha"] or len(data) != entry["size"]:
            raise AssertionError(entry["local_path"])
    return len(registry["sources"])


def original_placements_and_arcs():
    # These are all four original ordered placements, not odd-source swaps.
    placements = [(3, 3, 1), (3, -3, -1), (-3, 3, -1), (-3, -3, 1)]
    coefficients = defaultdict(int)
    for sink_offset, probe_offset, sign in placements:
        coefficients[sink_offset - probe_offset] += sp.Rational(sign, 4)
    if dict(coefficients) != {0: sp.Rational(1, 2),
                              6: sp.Rational(-1, 4),
                              -6: sp.Rational(-1, 4)}:
        raise AssertionError(coefficients)

    # Exercise each residue class of the original t modulo three and both
    # parities. The all-N lower powers are proved in the accompanying note.
    for period in (36, 39, 42):
        cut = period // 3
        if not (cut - 6 >= 6 and cut - 8 >= 4 and period - cut - 8 >= 16):
            raise AssertionError(period)
        left, right = sp.Rational(cut - 8, 2), sp.Rational(period - cut - 8, 2)
        equal(left + 3, sp.Rational(cut - 2, 2))
        equal(right + 3, sp.Rational(period - cut - 2, 2))
        if left == right:
            raise AssertionError("original unequal thermal arcs collapsed")

    ratio = sp.symbols("ratio", positive=True)
    equal(
        (ratio**3 - ratio**-3) / (2*(ratio**2 + 1 + ratio**-2)),
        (ratio - ratio**-1) / 2
    )


def complete_electric_magnetic_covariance():
    electric, magnetic, interference = sp.symbols(
        "electric magnetic interference", real=True
    )
    complete_current = magnetic + electric + 2*interference
    complete_supercurrent = magnetic + electric - 2*interference
    supercurrent_electric = interference - electric
    equal(complete_supercurrent - complete_current, -4*interference)
    equal(
        complete_supercurrent*electric - supercurrent_electric**2,
        magnetic*electric - interference**2
    )
    equal(
        complete_current*electric - (interference+electric)**2,
        magnetic*electric - interference**2
    )
    current_first_derivative, current_second_derivative, electric_first, electric_second = (
        sp.symbols("current_first_derivative current_second_derivative "
                   "electric_first electric_second", real=True)
    )
    equal(
        (current_first_derivative-2*electric_second)*electric_first
        -(current_second_derivative-2*electric_first)*electric_second,
        current_first_derivative*electric_first
        -current_second_derivative*electric_second
    )
    tensor = defaultdict(int)
    for label, coefficient in (("gamma_chi", 1), ("electric", -2)):
        tensor[(label, "electric")] += coefficient
        tensor[("electric", label)] -= coefficient
    nonzero_tensor = {key: value for key, value in tensor.items() if value}
    if nonzero_tensor != {
        ("gamma_chi", "electric"): 1,
        ("electric", "gamma_chi"): -1,
    }:
        raise AssertionError(nonzero_tensor)

    # Preserve both oriented heterogeneous terms until the real form:
    first, second = sp.symbols("first_orientation second_orientation", real=True)
    equal(
        magnetic + electric - first - second
        - (magnetic + electric + first + second),
        -2*(first + second)
    )


def determinant_full_probe_and_covariance():
    current_ratio = sp.symbols("current_ratio", real=True)
    ordinary_moment, gamma_moment = sp.symbols(
        "ordinary_moment gamma_moment", real=True
    )
    probe = sp.Matrix([-current_ratio, 1])
    metric = sp.Matrix([[1, current_ratio], [current_ratio, 1]])
    moment = sp.Matrix([[ordinary_moment, gamma_moment],
                        [gamma_moment, ordinary_moment]])
    equal((probe.T*metric*probe)[0], 1-current_ratio**2)
    equal(
        (probe.T*moment*probe)[0],
        (1+current_ratio**2)*ordinary_moment
        - 2*current_ratio*gamma_moment
    )

    electric_second, electric_first = sp.symbols(
        "electric_second electric_first", real=True
    )
    equal(
        -(probe.T*sp.Matrix([electric_second, electric_first]))[0],
        current_ratio*electric_second-electric_first
    )

    norm, first, second, coarse, fine, source_norm = sp.symbols(
        "norm first second coarse fine source_norm", real=True
    )
    gram = sp.Matrix([[norm, first, coarse],
                      [first, second, fine],
                      [coarse, fine, source_norm]])
    equal(
        (second-first**2/norm)*(source_norm-coarse**2/norm)
        - (fine-first*coarse/norm)**2,
        gram.det()/norm
    )


def independent_histories_and_all_factors():
    current_ratio, super_second, super_first, electric_second, electric_first = (
        sp.symbols("current_ratio super_second super_first "
                   "electric_second electric_first", real=True)
    )
    super_norm, electric_norm, interference = sp.symbols(
        "super_norm electric_norm interference", real=True
    )
    # Full real Gram of chi, gamma0 chi, complete S derivative, complete T derivative.
    gram = sp.Matrix([
        [1, current_ratio, super_second, electric_second],
        [current_ratio, 1, super_first, electric_first],
        [super_second, super_first, super_norm, interference],
        [electric_second, electric_first, interference, electric_norm]
    ])
    current_tensor = {(0, 1): sp.Integer(1), (1, 0): sp.Integer(-1)}
    source_tensor = {(2, 3): sp.Integer(1), (3, 2): sp.Integer(-1)}

    def tensor_pair(left, right, first_gram, second_gram):
        return sp.expand(sum(
            left_value*right_value*first_gram[i, k]*second_gram[j, l]
            for (i, j), left_value in left.items()
            for (k, l), right_value in right.items()
        ))

    numerator = super_second*electric_first-super_first*electric_second
    equal(tensor_pair(current_tensor, {(2, 3): 1}, gram, gram), numerator)
    equal(tensor_pair(current_tensor, source_tensor, gram, gram), 2*numerator)
    equal(tensor_pair(current_tensor, current_tensor, gram, gram),
          2*(1-current_ratio**2))
    equal(tensor_pair(source_tensor, source_tensor, gram, gram),
          2*(super_norm*electric_norm-interference**2))

    ordinary_first, gamma_first, ordinary_second, gamma_second = sp.symbols(
        "ordinary_first gamma_first ordinary_second gamma_second", real=True
    )
    for ordinary, gamma in ((ordinary_first, gamma_first),
                            (ordinary_second, gamma_second)):
        moment = sp.Matrix([[ordinary, gamma], [gamma, ordinary]])
        equal(tensor_pair(current_tensor, current_tensor, moment, moment),
              2*(ordinary**2-gamma**2))

    coarse, fine = sp.symbols("coarse fine", real=True)
    current_norm = 1-current_ratio**2
    first_moment = ordinary_first**2-gamma_first**2
    second_moment = ordinary_second**2-gamma_second**2
    source_norm = super_norm*electric_norm-interference**2
    full_tensor_gram = sp.Matrix([
        [2*current_norm, 2*first_moment, 2*coarse],
        [2*first_moment, 2*second_moment, 2*fine],
        [2*coarse, 2*fine, 2*source_norm]
    ])
    equal(
        (second_moment-first_moment**2/current_norm)
        * (source_norm-coarse**2/current_norm)
        - (fine-first_moment*coarse/current_norm)**2,
        full_tensor_gram.det()/(8*current_norm)
    )

    first_multiplier, second_multiplier = sp.symbols(
        "first_multiplier second_multiplier", real=True
    )
    equal(
        sp.Rational(1, 9)-first_multiplier*second_multiplier,
        (
            (sp.Rational(1, 3)-first_multiplier)
            *(sp.Rational(1, 3)+second_multiplier)
            +(sp.Rational(1, 3)+first_multiplier)
            *(sp.Rational(1, 3)-second_multiplier)
        )/2
    )
    # Two independent exact transfer ratios: this merely checks the kernel
    # bookkeeping, and is not a physical field or an endpoint example.
    first_multiplier = sp.Rational(4, 21)
    second_multiplier = sp.Rational(16, 273)
    if first_multiplier*second_multiplier == first_multiplier**2:
        raise AssertionError("two histories were collapsed to one energy")


def main():
    verified_sources = source_hashes()
    groups = (
        ("original four ordered placements and unequal thermal arcs",
         original_placements_and_arcs),
        ("full electric/magnetic signed covariance cancellation",
         complete_electric_magnetic_covariance),
        ("complete determinant probe and centered Gram identity",
         determinant_full_probe_and_covariance),
        ("independent-history tensor center, variance and factors of two",
         independent_histories_and_all_factors),
    )
    completed = []
    for title, check in groups:
        check()
        completed.append(title)
    print(json.dumps({
        "status": "PASS",
        "exact_method_groups": completed,
        "exact_method_group_count": len(completed),
        "immutable_source_blob_checks": verified_sources,
        "physical_integrals_evaluated": 0,
        "physical_endpoint_signs_certified": 0,
        "physical_tuned_families_constructed": 0,
        "completion_credit_claimed": 0
    }, indent=2))


if __name__ == "__main__":
    main()
