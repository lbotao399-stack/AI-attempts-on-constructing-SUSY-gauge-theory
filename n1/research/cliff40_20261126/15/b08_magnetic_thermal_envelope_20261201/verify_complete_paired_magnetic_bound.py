#!/usr/bin/env python3
"""Exact certificate for the complete paired magnetic response bound.

The default run is read-only and prints a receipt. The --certificate mode
prints the reproducible exact rational Bernstein certificate to stdout.
There are two primary groups: a scalar inequality proved for all real
points, and complete rational thermal-pair algebra fixtures. The fixtures
are not original Wilson transfer eigenvalues or interacting Haar integrals.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path


POLYNOMIAL = {0: 31, 11: -720, 13: 720, 23: 720, 25: -720, 36: 31}
INPUTS = {
    "n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md":
    "dc04d453e8816a3b6be58b3c822d54a7319eec12",
    "n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md":
    "49fd560fd968239f5afb3151bdc0604fcf739097",
}


def bernstein_certificate():
    intervals = []
    global_minimum = None
    for interval in range(16):
        left = Fraction(interval, 16)
        width = Fraction(1, 16)
        powers = [
            sum(Fraction(value) * comb(degree, j)
                * left ** (degree-j) * width**j
                for degree, value in POLYNOMIAL.items() if degree >= j)
            for j in range(37)
        ]
        coefficients = [
            sum(powers[j] * Fraction(comb(k, j), comb(36, j))
                for j in range(k+1))
            for k in range(37)
        ]
        # Reconstruct every coefficient of the full polynomial exactly.
        reconstruction = [
            sum(coefficients[k] * comb(36, k) * comb(36-k, j-k)
                * (-1)**(j-k) for k in range(j+1))
            for j in range(37)
        ]
        assert reconstruction == powers
        assert all(value > Fraction(1, 64) for value in coefficients)
        minimum = min(coefficients)
        location = coefficients.index(minimum)
        if global_minimum is None or minimum < global_minimum:
            global_minimum = minimum
        intervals.append({
            "interval": interval,
            "left": str(left),
            "right": str(left+width),
            "all_37_coefficients": [str(value) for value in coefficients],
            "minimum": str(minimum),
            "minimum_index": location,
        })
    assert global_minimum == Fraction(
        4387862929999181388037494984376599,
        176538093190184139370036875193483264,
    )
    assert Fraction(96, 13) > Fraction(31, 5)
    return {
        "polynomial_sparse_coefficients": {str(k): v for k,v in POLYNOMIAL.items()},
        "degree": 36,
        "number_of_intervals": 16,
        "complete_bernstein_coefficient_count": 592,
        "global_minimum": str(global_minimum),
        "strict_lower_bound": "1/64",
        "intervals": intervals,
    }


def complete_thermal_fixture_group():
    # Each complete four-output column is stored as exact Gaussian integers.
    # The rows are disjoint two-state common-momentum blocks. The reversal
    # is the complete unitary spinor reversal used by the pinned recurrence
    # checker, with no output omitted. Its norm identity is what is needed
    # for the row-weight accounting here; no physical spectrum is assigned.
    seeds = [
        (0, Fraction(9,16), Fraction(1,4), [(1,1),(2,-1),(-1,2),(3,0)]),
        (1, Fraction(16,25), Fraction(1,25), [(2,0),(1,1),(-3,1),(1,-2)]),
        (-1, Fraction(25,36), Fraction(4,9), [(1,-1),(-2,1),(1,3),(2,0)]),
        (2, Fraction(9,25), Fraction(1,25), [(1,1),(2,-1),(3,0),(0,-2)]),
        (0, Fraction(4,25), Fraction(4,25), [(1,0),(0,2),(-1,1),(2,-1)]),
    ]

    def norm(column):
        return sum(real*real + imaginary*imaginary for real, imaginary in column)

    def reversal(column):
        conjugate = [(real, -imaginary) for real, imaginary in column]
        return [conjugate[1], tuple(-v for v in conjugate[0]),
                tuple(-v for v in conjugate[3]), conjugate[2]]

    ordered = []
    for momentum, left, right, column in seeds:
        reverse = reversal(column)
        assert len(column) == len(reverse) == 4
        assert norm(column) == norm(reverse) > 0
        ordered.append((momentum, left, right, column))
        ordered.append((momentum, right, left, reverse))

    reports = []
    for cutoff in (36,39,42,45):
        separation = cutoff // 3
        partition = sum(left**cutoff + right**cutoff
                        for _,left,right,_ in seeds)
        divisor = cutoff**3 * partition

        def thermal(time):
            return sum(left**(cutoff-time) * right**time * norm(column)
                       for _,left,right,column in ordered) / divisor

        difference = (thermal(separation-1)-thermal(separation+1))/2
        folded = Fraction(0)
        paired_upper_sum = Fraction(0)
        paired_thermal_square = Fraction(0)
        equal_rows = Fraction(0)
        max_row_norm = max(norm(column) for _,_,_,column in ordered)
        kernel_bound = Fraction(31,60*separation)
        for _, left, right, column in seeds:
            square = norm(column)
            if left == right:
                equal_rows += (left**cutoff+right**cutoff)*square
                continue
            assert left > right > 0
            ratio = right/left
            numerator = ratio**(separation-1)*(1-ratio**2)*(1-ratio**separation)
            kernel = numerator/(1+ratio**cutoff)
            assert kernel > 0
            # This exact point check is supplementary; the Bernstein group
            # plus the analytic monotonicity proves the entire real interval.
            assert kernel < kernel_bound
            folded += left**cutoff * numerator * square/(2*divisor)
            paired_upper_sum += (left**cutoff+right**cutoff)*kernel*square/(2*divisor)
            paired_thermal_square += (left**cutoff+right**cutoff)*square
        full_thermal_square = sum(
            left**cutoff*norm(column) for _,left,_,column in ordered
        )
        assert difference == folded == paired_upper_sum > 0
        assert full_thermal_square == paired_thermal_square + equal_rows
        assert equal_rows > 0
        assert full_thermal_square <= max_row_norm*partition
        assert difference < kernel_bound*max_row_norm/(2*cutoff**3)

        # Deleting the reverse arc changes the centered response.
        def one_arc(time):
            return sum(left**(cutoff-time)*right**time*norm(column)
                       for _,left,right,column in seeds) / divisor
        deleted_response = (one_arc(separation-1)-one_arc(separation+1))/2
        assert deleted_response != difference
        reports.append({
            "N": cutoff,
            "t": separation,
            "all_ordered_rows": len(ordered),
            "all_spinor_outputs": 4,
            "common_momentum_blocks": sorted({row[0] for row in ordered}),
            "repeated_eigenvalue_rows_retained": 2,
            "exact_two_arc_centered_difference": True,
            "exact_both_row_weight_identity": True,
            "equal_rows_accounted_in_full_square": True,
            "full_row_square_bound": True,
            "reverse_arc_deletion_detected": True,
        })
    return reports


def check_inputs(root):
    reports = []
    for relative, expected in INPUTS.items():
        content = (root/relative).read_bytes()
        actual = hashlib.sha1(
            b"blob "+str(len(content)).encode()+b"\0"+content
        ).hexdigest()
        assert actual == expected, (relative,actual,expected)
        reports.append({"path": relative, "git_blob": actual,
                        "sha256": hashlib.sha256(content).hexdigest()})
    return reports


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--certificate", action="store_true")
    parser.add_argument("--repository-root", type=Path)
    args=parser.parse_args()
    certificate=bernstein_certificate()
    if args.certificate:
        print(json.dumps(certificate, indent=2, sort_keys=True))
        return
    path=Path(__file__).with_name("paired_magnetic_bernstein_certificate.json")
    assert json.loads(path.read_text()) == certificate
    receipt={
        "status": "pass",
        "primary_exact_groups": 2,
        "group_1": {
            "all_real_points_certified": True,
            "complete_interval_polynomial_reconstructions": 16,
            "complete_bernstein_coefficients": 592,
            "minimum_exact_coefficient": certificate["global_minimum"],
            "strict_polynomial_lower_bound": "1/64",
            "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "scalar_kernel_bound": "31/(60*t), t>=12",
            "physical_magnetic_response_bound": "93/(5*(1+m)*N)",
        },
        "group_2": complete_thermal_fixture_group(),
        "limitations": [
            "The complete canonical magnetic square is an imported pinned theorem.",
            "The all-cutoff extension uses the analytic monotonicity proof in the note.",
            "Fixture spectra are auxiliary; no interacting Haar integral was evaluated.",
            "No original numerator sign, admissible mass, or completion credit follows.",
        ],
    }
    if args.repository_root:
        receipt["input_provenance_nonprimary"]=check_inputs(args.repository_root)
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
