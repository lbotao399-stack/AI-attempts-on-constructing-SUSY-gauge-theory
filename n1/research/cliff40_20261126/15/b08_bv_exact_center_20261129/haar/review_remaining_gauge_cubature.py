#!/usr/bin/env python3
"""Independent read-only replay of the remaining-Haar error calculation.

Imports the author's functions without calling its main. Writes only
this reviewer's receipt when --write is explicitly supplied.
"""

import argparse
import hashlib
import json
from pathlib import Path
import runpy

import sympy as sp


ROOT = Path(__file__).resolve().parent
AUTHOR = ROOT.parent / "gauge_error"
FILES = (
    "remaining_gauge_cubature.md",
    "verify_remaining_gauge_cubature.py",
    "remaining_gauge_cubature_certificate.json",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    pins = {name: digest(AUTHOR / name) for name in FILES}
    functions = runpy.run_path(str(AUTHOR / "verify_remaining_gauge_cubature.py"), run_name="haar_review")
    replay = {
        "scientific_groups": {
            "positive_one_link_haar_rule": functions["exact_haar_rule"](),
            "complete_gauge_tail_and_force_contacts": functions["weight_tail_and_contacts"](),
            "two_history_normalization_and_degree_arithmetic": functions["normalization_and_polynomial_degrees"](),
            "prescribed_trajectory_degree_enclosures": functions["trajectory_degrees"](),
            "signed_two_history_error_gram": functions["signed_two_history_error_gram"](),
        },
        "provenance_separate_from_science": functions["provenance"](),
        "original_physical_centers_evaluated": 0,
        "original_mass_bracket_certified": False,
        "completion_increment": 0,
        "scientific_group_count": 5,
    }
    assert replay == json.loads((AUTHOR / "remaining_gauge_cubature_certificate.json").read_text())

    # Independently reconstruct the original Clifford frame, without using
    # the author's cubature or its auxiliary complex polynomial fixture.
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    zero = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I * sigma).col_join((-sp.I * sigma).row_join(zero))
        for sigma in pauli
    ]
    full_conjugation = gamma[1] * gamma[3]
    assertions = 0

    def check_matrix(actual, expected):
        nonlocal assertions
        for value in actual - expected:
            assert sp.simplify(value) == 0
            assertions += 1

    for matrix in gamma:
        check_matrix(full_conjugation * matrix.conjugate() * full_conjugation.inv(), matrix)
        assert ((sp.eye(4) - matrix) / 2).rank() == 2
        assertions += 1
    check_matrix(full_conjugation.T * charge * full_conjugation, charge)
    check_matrix(full_conjugation * gamma[0] - gamma[0] * full_conjugation, sp.zeros(4))
    for readout in (charge, charge * gamma[0]):
        check_matrix(full_conjugation.inv().T * readout * full_conjugation.inv(), readout)
    assert full_conjugation.det() == 1
    assertions += 1
    assert {name: digest(AUTHOR / name) for name in FILES} == pins
    result = {
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/signed_haar_38",
        "author_file_sha256": pins,
        "author_five_group_replay": "passed with exact equality to frozen certificate",
        "independent_full_spinor_conjugation_and_rank_assertions": assertions,
        "finite_real_weight_extension": "proved using full Berezin conjugation; no positive Pfaffian assumption",
        "replay": replay,
        "physical_centers_computed_by_review": 0,
        "acceptance_credit": "0",
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = ROOT / "remaining_gauge_cubature_independent_replay.json"
    if arguments.write:
        target.write_text(text)
    else:
        assert target.read_text() == text
    print(text, end="")


if __name__ == "__main__":
    main()
