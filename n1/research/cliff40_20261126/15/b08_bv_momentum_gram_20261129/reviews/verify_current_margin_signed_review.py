#!/usr/bin/env python3
"""Distinct read-only review of the complete signed momentum relation.

Independent rational sparse-polynomial and Laurent arithmetic; no SymPy
or author module is imported. The final author replay is a separate step.
This reviewer contributes zero primary scientific method groups.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
SIGNED = PACKET / "signed"
INPUT = "241518db6c7078a89101b7c955c6997ca5dba7c6"
TREE = "05b46f992853aaa063f029d7cc6b3f994bc1ae9e"
RECEIPT = HERE / "current_margin_signed_review.json"
DOCUMENT = HERE / "current_margin_signed_review.md"
AUTHOR_PROOF = "complete_momentum_signed_ward_relation.md"
AUTHOR_PROGRAM = "verify_complete_momentum_signed_ward_relation.py"
AUTHOR_RECEIPT = "complete_momentum_signed_ward_relation_receipt.json"
FROZEN_AUTHOR = {
    AUTHOR_PROOF: "4fb666a4ed13b5f8e88587b3e799e0866d0f7e8ab03eed3980c91bb68737aa20",
    AUTHOR_PROGRAM: "f7e8994e7b6915077315357d636bbc5aa919a6acbe812ca23f57b2211dbc35ef",
    "source_provenance.json": "5e2210e4f06f1db32f20b04b2d2c5f0ffe9e4fe83ae3abbb34d844ac9f3eb400",
}
# Independently matched to the fresh complete PR234 tree before review.
PINNED_BLOBS = {
    "inputs/original_condition.md": "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
    "inputs/current_and_ward.md": "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
    "inputs/physical_current_discrete_wronskian.md": "fea56c07aefea11f69174a4652f3d9c40f340e37",
    "inputs/original_electric_magnetic_derivative_gram.md": "49fd560fd968239f5afb3151bdc0604fcf739097",
    "inputs/original_ward_common_zero_geometry.md": "878b4443251dbf02417eccb338b9781de718b051",
}


class Polynomial:
    """Finite Laurent polynomial over rational numbers, in a fixed ring."""

    def __init__(self, dimension, coefficients=None):
        self.dimension = dimension
        self.coefficients = {
            powers: Fraction(value)
            for powers, value in (coefficients or {}).items() if value
        }
        assert all(len(powers) == dimension for powers in self.coefficients)

    @classmethod
    def constant(cls, dimension, value):
        return cls(dimension, {(0,) * dimension: Fraction(value)})

    @classmethod
    def monomial(cls, dimension, index, exponent=1):
        powers = [0] * dimension
        powers[index] = exponent
        return cls(dimension, {tuple(powers): Fraction(1)})

    def coerce(self, value):
        if isinstance(value, Polynomial):
            assert value.dimension == self.dimension
            return value
        return Polynomial.constant(self.dimension, value)

    def __add__(self, value):
        other = self.coerce(value)
        result = dict(self.coefficients)
        for powers, coefficient in other.coefficients.items():
            result[powers] = result.get(powers, Fraction(0)) + coefficient
        return Polynomial(self.dimension, result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(self.dimension, {
            powers: -coefficient for powers, coefficient in self.coefficients.items()
        })

    def __sub__(self, value):
        return self + (-self.coerce(value))

    def __rsub__(self, value):
        return self.coerce(value) + (-self)

    def __mul__(self, value):
        other = self.coerce(value)
        result = {}
        for left_powers, left_coefficient in self.coefficients.items():
            for right_powers, right_coefficient in other.coefficients.items():
                powers = tuple(a + b for a, b in zip(left_powers, right_powers))
                result[powers] = result.get(powers, Fraction(0)) + left_coefficient * right_coefficient
        return Polynomial(self.dimension, result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        result = Polynomial.constant(self.dimension, 1)
        base = self
        while exponent:
            if exponent & 1:
                result = result * base
            base = base * base
            exponent //= 2
        return result

    def derivative(self, index):
        result = {}
        for powers, coefficient in self.coefficients.items():
            if powers[index]:
                new_powers = list(powers)
                new_powers[index] -= 1
                result[tuple(new_powers)] = coefficient * powers[index]
        return Polynomial(self.dimension, result)

    def __eq__(self, value):
        other = self.coerce(value)
        return self.coefficients == other.coefficients


def variables(dimension):
    return [Polynomial.monomial(dimension, index) for index in range(dimension)]


def ward_checks():
    values = variables(15)
    c1, c2, dc1, dc2, b1, b2, mass, partition = values[:8]
    dm_c1, dm_c2, dm_dc1, dm_dc2, dm_b1, dm_b2, dm_partition = values[8:]
    source1, source2 = -b1 - mass*c1, -b2 - mass*c2
    electric1 = Fraction(1, 2)*(dc2-source1)
    electric2 = Fraction(1, 2)*(dc1-source2)
    numerator = source2*electric1 - source1*electric2
    determinant = c1*electric2 - c2*electric1
    wronskian = c1*dc1-c2*dc2
    longitudinal = dc1*b1-dc2*b2
    transverse = c1*b2-c2*b1
    assert 2*numerator == mass*wronskian+longitudinal
    assert 2*determinant == wronskian+transverse
    assert wronskian*electric1 == c1*numerator+dc2*determinant
    assert wronskian*electric2 == c2*numerator+dc1*determinant
    assert numerator == dc1*electric1-dc2*electric2

    derivative_values = [
        dm_c1, dm_c2, dm_dc1, dm_dc2, dm_b1, dm_b2,
        Polynomial.constant(15, 1), dm_partition,
    ]

    def mass_derivative(polynomial):
        return sum(polynomial.derivative(index)*derivative_values[index]
                   for index in range(8))

    full_numerator = partition**2*numerator
    full_relation = mass*wronskian+longitudinal
    assert (
        2*mass_derivative(full_numerator)
        - partition**2*(wronskian+mass*mass_derivative(wronskian)
                        +mass_derivative(longitudinal))
        - 2*partition*dm_partition*full_relation
    ) == 0
    return {
        "longitudinal_numerator_identity": "passed",
        "transverse_determinant_identity": "passed",
        "both_complete_inverse_identities": "passed",
        "full_mass_derivative_including_explicit_partition_response": "passed",
        "normalized_readout_derivatives_retained": True,
        "physical_readout_values_assigned": 0,
    }


def gram_checks():
    electric, magnetic, mixed = variables(3)
    current = electric+magnetic+2*mixed
    difference = electric+magnetic-2*mixed
    cross = electric-magnetic
    assert current*difference-cross**2 == 4*(electric*magnetic-mixed**2)
    assert current-difference == 4*mixed
    assert 2*(electric+mixed)-current == cross
    return {
        "full_real_Gram_congruence_determinant_multiplier": 4,
        "all_four_source_terms_retained": True,
        "feasible_set_ratio_numerator_identity": "passed",
        "actual_integrated_mixed_source_sign_evaluated": False,
    }


def thermal_checks():
    r, s, first, second = variables(4)
    inverse_r = Polynomial.monomial(4, 0, -1)
    inverse_s = Polynomial.monomial(4, 1, -1)
    forward_first, forward_second = first*s*inverse_r, second*r*inverse_s
    backward_first, backward_second = first*r*inverse_s, second*s*inverse_r
    energy_difference = r*inverse_s-s*inverse_r
    ordinary = Fraction(1, 2)*(
        forward_first+forward_second-backward_first-backward_second)
    gamma = Fraction(1, 2)*(
        -forward_first+forward_second+backward_first-backward_second)
    assert ordinary == -Fraction(1, 2)*energy_difference*(first-second)
    assert gamma == Fraction(1, 2)*energy_difference*(first+second)

    checked = []
    for period in (36, 39):
        time = period//3
        r2, s2 = variables(2)
        inverse_r2 = Polynomial.monomial(2, 0, -1)
        inverse_s2 = Polynomial.monomial(2, 1, -1)

        def weights(separation):
            return (r2**(period-separation-2)*s2**(separation-2),
                    r2**(separation-2)*s2**(period-separation-2))

        first0, second0 = weights(time)
        first_plus, second_plus = weights(time+1)
        first_minus, second_minus = weights(time-1)
        factor = r2*inverse_s2-s2*inverse_r2
        assert Fraction(1, 2)*(first_plus+second_plus-first_minus-second_minus) == (
            -Fraction(1, 2)*factor*(first0-second0))
        assert Fraction(1, 2)*(-first_plus+second_plus+first_minus-second_minus) == (
            Fraction(1, 2)*factor*(first0+second0))
        checked.append({"N": period, "t": time,
                        "arc_powers": [period-time-2, time-2]})
    return {
        "generic_independent_weight_Laurent_identities": "passed",
        "finite_complete_arc_checks": checked,
        "ordinary_mixed_response_sign": "negative",
        "gamma0_mixed_response_sign": "positive",
        "equal_eigenvalue_centered_derivative": 0,
        "physical_eigenvalues_assigned": 0,
    }


def independent_momentum_product_checks():
    entries = variables(16)
    first, second, third, fourth = [
        entries[4*index:4*(index+1)] for index in range(4)]
    full = sum(first)*sum(fourth)-sum(second)*sum(third)
    ordered = sum(first[left]*fourth[right]-second[left]*third[right]
                  for left in range(4) for right in range(4))
    diagonal = sum(first[index]*fourth[index]-second[index]*third[index]
                   for index in range(4))
    assert full == ordered
    assert full != diagonal
    assert len((full-diagonal).coefficients) == 24
    return {
        "formal_complete_sector_count": 4,
        "ordered_independent_sector_pairs_checked": 16,
        "off_diagonal_product_monomials_retained": 24,
        "physical_sector_coefficients_assigned": 0,
    }


def matrix_product(left, right):
    return [[sum(left[row][middle]*right[middle][column]
                 for middle in range(len(right)))
             for column in range(len(right[0]))]
            for row in range(len(left))]


def matrix_negative(matrix):
    return [[-entry for entry in row] for row in matrix]


def spinor_checks():
    gamma0 = [[int(row == column)*(1 if row < 2 else -1)
               for column in range(4)] for row in range(4)]
    charge = [[0, 0, 0, 1],
              [0, 0, -1, 0],
              [0, 1, 0, 0],
              [-1, 0, 0, 0]]
    reflection = matrix_negative(matrix_product(charge, gamma0))
    identity = [[int(row == column) for column in range(4)] for row in range(4)]
    assert matrix_product(gamma0, gamma0) == identity
    assert matrix_product(reflection, reflection) == identity
    assert [list(row) for row in zip(*reflection)] == reflection
    assert matrix_product(matrix_product(gamma0, reflection), gamma0) == matrix_negative(reflection)
    return {
        "complete_spinor_dimension": 4,
        "gamma0_transition_norm_preserved": True,
        "coherent_adjoint_conjugated_to_negative": True,
        "unmodified_S0_readout_identification_permitted": False,
    }


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def packet_binding(path):
    raw = path.read_bytes()
    return {"path": path.relative_to(PACKET).as_posix(),
            "sha256": sha256(raw), "bytes": len(raw)}


def source_bindings():
    for name, expected in FROZEN_AUTHOR.items():
        assert sha256((SIGNED/name).read_bytes()) == expected, name
    provenance = json.loads((SIGNED/"source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert len(provenance["sources"]) == 5
    assert {row["copy"] for row in provenance["sources"]} == set(PINNED_BLOBS)
    bindings = [packet_binding(SIGNED/name)
                for name in (AUTHOR_PROOF, AUTHOR_PROGRAM, AUTHOR_RECEIPT,
                             "source_provenance.json")]
    for row in provenance["sources"]:
        assert row["input_commit"] == INPUT
        copy = SIGNED/row["copy"]
        original = REPOSITORY/row["repository_path"]
        raw = copy.read_bytes()
        assert original.read_bytes() == raw
        assert len(raw) == row["bytes"] and sha256(raw) == row["sha256"]
        assert git_blob(raw) == row["git_blob"] == PINNED_BLOBS[row["copy"]]
        bindings.append(packet_binding(copy))
        bindings.append({
            "repository_path": row["repository_path"], "bytes": len(raw),
            "sha256": sha256(raw), "git_blob": git_blob(raw),
        })
    bindings.extend([packet_binding(DOCUMENT), packet_binding(Path(__file__).resolve())])
    return bindings


def replay_author():
    completed = subprocess.run(
        [sys.executable, "-I", "-B", str(SIGNED/AUTHOR_PROGRAM)],
        cwd=REPOSITORY, text=True, capture_output=True, check=True, timeout=180)
    result = json.loads(completed.stdout)
    frozen = json.loads((SIGNED/AUTHOR_RECEIPT).read_text())
    assert result == frozen
    assert result["status"] == "passed"
    assert result["input_commit"] == INPUT and result["input_tree"] == TREE
    assert result["primary_scientific_method_groups"] == 1
    assert result["new_completion_credit"] == 0
    assert result["source_inputs_checked"] == 5
    return {
        "command": "python3 -I -B signed/"+AUTHOR_PROGRAM,
        "exit_code": completed.returncode,
        "complete_stdout_equals_frozen_author_receipt": True,
        "stdout_sha256": sha256(completed.stdout.encode()),
        "primary_groups_replayed": 1,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    checks = {
        "same_mass_Ward": ward_checks(),
        "complete_source_Gram": gram_checks(),
        "paired_thermal": thermal_checks(),
        "independent_momentum_products": independent_momentum_product_checks(),
        "complete_spinor_adjoint": spinor_checks(),
    }
    bindings = source_bindings()
    replay = replay_author()
    result = {
        "status": "passed",
        "review_date": "29 November 2026, America/New_York",
        "human_operator": "Li Botao",
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "reviewed_author": "ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance",
        "review_kind": "Distinct internal AI analytic review, independent rational arithmetic and read-only author replay; not external human review or formal proof verification.",
        "review_inception_commit": INPUT,
        "input_commit": INPUT,
        "input_tree": TREE,
        "bindings": bindings,
        "review_document_sha256": sha256(DOCUMENT.read_bytes()),
        "review_verifier_sha256": sha256(Path(__file__).read_bytes()),
        "independent_arithmetic_runtime": "Python standard-library fractions.Fraction sparse Laurent polynomials",
        "independent_checks": checks,
        "author_replay": replay,
        "original_source_blobs_matched_to_complete_input_tree": 5,
        "primary_scientific_method_groups_reviewed": 1,
        "additional_primary_groups": 0,
        "new_completion_credit": 0,
        "reviewed_score": "1011/25",
        "actual_current_and_all_equal_momentum_states_retained": True,
        "both_thermal_arcs_and_independent_histories_retained": True,
        "all_original_Wilson_and_cubic_contacts_retained": True,
        "physical_current_margin_certified": False,
        "physical_integrated_origin_exclusion_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_determinant_margin_certified": False,
        "original_admissible_small_ratio_family_certified": False,
        "physical_original_haar_centers_evaluated": 0,
        "ward_and_ledger_unchanged": True,
    }
    encoded = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen review receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
