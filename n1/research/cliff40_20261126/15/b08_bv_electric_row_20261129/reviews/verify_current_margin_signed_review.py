#!/usr/bin/env python3
"""Distinct read-only review of the complete inherited mass-contact diagnostic.

Independent integer-Gaussian Clifford/exterior arithmetic and rational
polynomials; no author module or symbolic algebra library is imported.
Zero additional primary scientific groups.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
SIGNED = PACKET/"signed"
INPUT = "f029481e684c69c9d0a0d69da4dccae9fedb08a9"
TREE = "b67e0620e3d8ee4b0f5e31a34314987b7a4732df"
DOCUMENT = HERE/"current_margin_signed_review.md"
RECEIPT = HERE/"current_margin_signed_review.json"
PROOF = "complete_longitudinal_mass_contact.md"
PROGRAM = "verify_complete_longitudinal_mass_contact.py"
AUTHOR_RECEIPT = "complete_longitudinal_mass_contact_receipt.json"
FROZEN = {
    PROOF: "1283f8a2b93320bd0f4347be5f1db974274012cf0b0715cd29584f26366acf7d",
    PROGRAM: "418e005de607309657571be00ef3a1449f3c98e98c531d6573403a50c5639fe0",
    "source_provenance.json": "f67e8c955d41d7d1196449702540d322463a4c05d2a5c3123c86bd93087a25b1",
}
PINNED_BLOBS = {
    "inputs/original_condition.md": "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
    "inputs/current_and_ward.md": "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
    "inputs/complete_momentum_signed_ward_relation.md": "f4c5187ce2fd4bf8644c644cdb706b7da55e82e0",
    "inputs/prior_marked_signal_acceptance.md": "cef8d2a7946dd1d64c950a36e57ff6d699dc9179",
    "inputs/thermal_response.md": "23fdfe029212e1ea07a638a82aeb67a2a63dc7e4",
    "inputs/full_ward_numerator_calibration.md": "7045cdbdfecc4a2fb134032bbe202d44d89764ef",
    "inputs/original_electric_magnetic_derivative_gram.md": "49fd560fd968239f5afb3151bdc0604fcf739097",
    "inputs/original_ward_common_zero_geometry.md": "878b4443251dbf02417eccb338b9781de718b051",
}


def gaussian(value):
    return value if isinstance(value, tuple) else (int(value), 0)


def gadd(left, right):
    a, b = gaussian(left)
    c, d = gaussian(right)
    return a+c, b+d


def gmul(left, right):
    a, b = gaussian(left)
    c, d = gaussian(right)
    return a*c-b*d, a*d+b*c


def gneg(value):
    a, b = gaussian(value)
    return -a, -b


def matrix(rows):
    return [[gaussian(entry) for entry in row] for row in rows]


def transpose(value):
    return [list(row) for row in zip(*value)]


def mmul(left, right):
    return [[gsum(gmul(left[row][middle], right[middle][column])
                  for middle in range(len(right)))
             for column in range(len(right[0]))]
            for row in range(len(left))]


def gsum(values):
    result = (0, 0)
    for value in values:
        result = gadd(result, value)
    return result


def mscale(value, scalar):
    return [[gmul(entry, scalar) for entry in row] for row in value]


def madd(left, right):
    return [[gadd(a, b) for a, b in zip(row1, row2)]
            for row1, row2 in zip(left, right)]


def eclean(value):
    return {word: gaussian(coefficient) for word, coefficient in value.items()
            if gaussian(coefficient) != (0, 0)}


def eadd(left, right):
    result = dict(left)
    for word, value in right.items():
        result[word] = gadd(result.get(word, (0, 0)), value)
    return eclean(result)


def escale(value, scalar):
    return eclean({word: gmul(coefficient, scalar)
                   for word, coefficient in value.items()})


def emul(left, right):
    result = {}
    for first, first_value in left.items():
        for second, second_value in right.items():
            if set(first).intersection(second):
                continue
            parity = sum(a > b for a in first for b in second)
            word = tuple(sorted(first+second))
            coefficient = gmul(gmul(first_value, second_value), (-1)**parity)
            result[word] = gadd(result.get(word, (0, 0)), coefficient)
    return eclean(result)


def ederivative(value, index):
    result = {}
    for word, coefficient in value.items():
        if index in word:
            position = word.index(index)
            result[word[:position]+word[position+1:]] = gmul(coefficient, (-1)**position)
    return eclean(result)


def full_scalar_contact():
    identity = matrix([[int(row == column) for column in range(4)]
                       for row in range(4)])
    gamma0 = matrix([[int(row == column)*(1 if row < 2 else -1)
                      for column in range(4)] for row in range(4)])
    pauli = [
        matrix([[0, 1], [1, 0]]),
        matrix([[0, (0, -1)], [(0, 1), 0]]),
        matrix([[1, 0], [0, -1]]),
    ]
    gamma = [gamma0]
    for item in pauli:
        spatial = matrix([[0]*4 for _ in range(4)])
        for row in range(2):
            for column in range(2):
                spatial[row][column+2] = gmul((0, 1), item[row][column])
                spatial[row+2][column] = gmul((0, -1), item[row][column])
        gamma.append(spatial)
    charge = matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                     [0, 1, 0, 0], [-1, 0, 0, 0]])
    assert transpose(charge) == mscale(charge, -1)
    for mu in range(4):
        assert mmul(transpose(gamma[mu]), charge) == mscale(mmul(charge, gamma[mu]), -1)
        for nu in range(4):
            assert madd(mmul(gamma[mu], gamma[nu]), mmul(gamma[nu], gamma[mu])) == (
                mscale(identity, 2*int(mu == nu)))

    scalar = {}
    for color in range(3):
        for first in range(4):
            for second in range(first+1, 4):
                if charge[first][second] != (0, 0):
                    scalar[(4*color+first, 4*color+second)] = charge[first][second]
    powers = [{(): (1, 0)}]
    for _ in range(7):
        powers.append(emul(powers[-1], scalar))
    assert len(powers[6]) == 1 and powers[7] == {}
    power_checks = 0
    for index in range(12):
        for order in range(1, 8):
            assert ederivative(powers[order], index) == escale(
                emul(powers[order-1], ederivative(scalar, index)), order)
            power_checks += 1

    contact_checks = 0
    for color in range(3):
        for mu in range(4):
            for nu in range(mu+1, 4):
                curvature = mmul(gamma[mu], gamma[nu])
                assert mmul(transpose(curvature), charge) == mscale(mmul(charge, curvature), -1)
                for spinor in range(4):
                    actual = {}
                    for output in range(4):
                        actual = eadd(actual, escale(
                            ederivative(scalar, 4*color+output),
                            gneg(curvature[output][spinor])))
                    expected = eclean({
                        (4*color+output,): mmul(charge, curvature)[spinor][output]
                        for output in range(4)})
                    assert actual == expected
                    contact_checks += 1
    return {
        "complete_spinor_positions": 4,
        "complete_adjoint_colors": 3,
        "complete_curvature_planes": 6,
        "full_local_exterior_generators": 12,
        "directionwise_graded_scalar_power_checks": power_checks,
        "independent_curvature_color_spinor_contact_checks": contact_checks,
        "scalar_power_six_nonzero_and_power_seven_zero": True,
        "arithmetic": "exact Gaussian integers and ordered exterior tuples",
        "physical_source_coefficients_assigned": 0,
    }


class Polynomial:
    def __init__(self, coefficients=None):
        self.terms = {word: Fraction(value) for word, value in (coefficients or {}).items() if value}

    @staticmethod
    def constant(value):
        return Polynomial({(): value})

    @staticmethod
    def variable(index):
        return Polynomial({(index,): 1})

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Polynomial) else Polynomial.constant(value)

    def __add__(self, value):
        result = dict(self.terms)
        for word, coefficient in self.coerce(value).terms.items():
            result[word] = result.get(word, Fraction(0))+coefficient
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({word: -coefficient for word, coefficient in self.terms.items()})

    def __sub__(self, value):
        return self+(-self.coerce(value))

    def __rsub__(self, value):
        return self.coerce(value)+(-self)

    def __mul__(self, value):
        result = {}
        for first, a in self.terms.items():
            for second, b in self.coerce(value).terms.items():
                word = tuple(sorted(first+second))
                result[word] = result.get(word, Fraction(0))+a*b
        return Polynomial(result)

    __rmul__ = __mul__

    def __eq__(self, value):
        return self.terms == self.coerce(value).terms


def full_longitudinal_cancellation():
    c1, c2, d1, d2, tau1, tau2, c1s, c2s, d1s, d2s, tau1s, tau2s, mass = (
        Polynomial.variable(index) for index in range(13))
    s1, s2 = d2-2*tau1, d1-2*tau2
    s1s, s2s = d2s-2*tau1s, d1s-2*tau2s
    b1, b2 = -s1-mass*c1, -s2-mass*c2
    b1s, b2s = c1-s1s-mass*c1s, c2-s2s-mass*c2s
    wronskian = c1*d1-c2*d2
    full_mass_terms = mass*(c1s*d1+c1*d1s-c2s*d2-c2*d2s)
    complete = (wronskian-full_mass_terms
                -d1s*b1-d1*b1s+d2s*b2+d2*b2s)
    target = -2*(d1s*tau1+d1*tau1s-d2s*tau2-d2*tau2s)
    assert complete == target
    omitted_contact = (wronskian-full_mass_terms
                       -d1s*b1-d1*(b1s-c1)+d2s*b2+d2*(b2s-c2))
    assert omitted_contact-target == wronskian

    # Differentiate an independent-history product by updating its
    # ordered insertion counts, without assigning either history a value.
    allocations = {(0, 0): 1}
    for order in range(10):
        assert allocations == {(index, order-index): (-1)**order*comb(order, index)
                               for index in range(order+1)}
        following = {}
        for (first, second), coefficient in allocations.items():
            following[(first+1, second)] = following.get((first+1, second), 0)-coefficient
            following[(first, second+1)] = following.get((first, second+1), 0)-coefficient
        allocations = following

    a, cross, gplus, c1, c2, d1, tau2 = (
        Polynomial.variable(index) for index in range(7))
    tau1 = -(a+cross)
    numerator = d1*tau1+gplus*tau2
    determinant = c1*tau2-c2*tau1
    wronskian = c1*d1+c2*gplus
    assert gplus*determinant-wronskian*(a+cross) == c1*numerator

    partition, scalar_mean, numerator, derivative = (
        Polynomial.variable(index) for index in range(4))
    partition_derivative = -partition*scalar_mean
    quotient_numerator = derivative*partition*partition-2*numerator*partition*partition_derivative
    assert quotient_numerator == partition*partition*(derivative+2*scalar_mean*numerator)
    return {
        "all_explicit_mass_terms_and_entire_Wronskian_cancelled": True,
        "spurious_Wronskian_if_scalar_contact_is_omitted": "detected",
        "independent_history_product_orders_checked": list(range(10)),
        "full_partition_normalization_contact_retained": True,
        "direct_feasible_A_plus_C_identity": "passed",
        "stronger_cross_sign_assumed": False,
        "actual_current_divisor_replaced": False,
    }


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def binding(path):
    raw = path.read_bytes()
    return {"path": path.relative_to(PACKET).as_posix(),
            "sha256": digest(raw), "bytes": len(raw)}


def source_bindings():
    for name, expected in FROZEN.items():
        assert digest((SIGNED/name).read_bytes()) == expected, name
    provenance = json.loads((SIGNED/"source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert len(provenance["sources"]) == 8
    assert {row["copy"] for row in provenance["sources"]} == set(PINNED_BLOBS)
    rows = [binding(SIGNED/name) for name in
            (PROOF, PROGRAM, AUTHOR_RECEIPT, "source_provenance.json")]
    for row in provenance["sources"]:
        raw = (SIGNED/row["copy"]).read_bytes()
        assert raw == (REPOSITORY/row["repository_path"]).read_bytes()
        assert len(raw) == row["bytes"] and digest(raw) == row["sha256"]
        assert git_blob(raw) == row["git_blob"] == PINNED_BLOBS[row["copy"]]
        assert row["input_commit"] == INPUT
        rows.append(binding(SIGNED/row["copy"]))
        rows.append({"repository_path": row["repository_path"],
                     "sha256": digest(raw), "bytes": len(raw), "git_blob": git_blob(raw)})
    rows.extend((binding(DOCUMENT), binding(Path(__file__).resolve())))
    return rows


def replay_author():
    completed = subprocess.run([sys.executable, "-I", "-B", str(SIGNED/PROGRAM)],
                               cwd=REPOSITORY, text=True, capture_output=True,
                               check=True, timeout=180)
    value = json.loads(completed.stdout)
    assert value == json.loads((SIGNED/AUTHOR_RECEIPT).read_text())
    assert value["status"] == "passed"
    assert value["primary_scientific_method_groups"] == 0
    assert value["diagnostic_method_groups"] == 1
    assert value["original_input_copies_verified"] == 8
    return {"complete_stdout_equals_frozen_author_receipt": True,
            "stdout_sha256": digest(completed.stdout.encode()),
            "exit_code": completed.returncode,
            "primary_groups_replayed": 0, "diagnostic_groups_replayed": 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "status": "passed",
        "review_date": "29 November 2026, America/New_York",
        "human_operator": "Li Botao",
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "reviewed_author": "ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance",
        "review_kind": "Distinct internal AI analytic review with independent exact arithmetic and read-only author replay; not external human review or formal proof-system verification.",
        "review_inception_commit": INPUT, "input_commit": INPUT, "input_tree": TREE,
        "bindings": source_bindings(),
        "review_document_sha256": digest(DOCUMENT.read_bytes()),
        "review_verifier_sha256": digest(Path(__file__).read_bytes()),
        "independent_checks": {
            "complete_scalar_contact": full_scalar_contact(),
            "longitudinal_mass_cancellation": full_longitudinal_cancellation(),
        },
        "author_replay": replay_author(),
        "original_source_blobs_matched_to_complete_input_tree": 8,
        "primary_scientific_method_groups_reviewed": 0,
        "diagnostic_method_groups_reviewed": 1,
        "additional_primary_groups": 0,
        "new_completion_credit": 0,
        "physical_current_margin_certified": False,
        "physical_positive_electric_row_margin_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_origin_exclusion_certified": False,
        "physical_determinant_margin_certified": False,
        "original_admissible_small_ratio_family_certified": False,
        "physical_integrals_evaluated": 0,
        "actual_c2_and_both_thermal_arcs_retained": True,
        "full_mass_Wilson_and_source_contacts_retained": True,
        "independent_physical_histories_retained": True,
        "ward_and_ledger_unchanged": True,
        "reviewed_score": "1011/25",
    }
    encoded = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen review receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
