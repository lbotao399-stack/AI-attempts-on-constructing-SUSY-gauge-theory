#!/usr/bin/env python3
"""Exact auxiliary controls for the signed coupling-reset transfer.

Human operator: Li Botao. Author: GPT-6 Astra Pro, root agent, Issue #110.
This verifies finite statements, not positivity or all-scale bounds for Wilson SYM.
Python standard library only. No floating-point tolerances are used.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json


def mean(values):
    values = tuple(values)
    return sum(values, Fraction(0)) / len(values)


def push(kernel, fine):
    return [
        mean(kernel[u][v] * fine[u] for u in range(len(fine)))
        for v in range(len(kernel[0]))
    ]


def check_markov():
    checks = 0
    for numerator in range(17):
        entry = Fraction(numerator, 8)
        kernel = ((entry, 2-entry), (2-entry, entry))
        assert all(mean(row) == 1 for row in kernel)
        assert all(x >= 0 for row in kernel for x in row)
        for f0, f1 in product(range(-4, 5), repeat=2):
            fine = (Fraction(f0), Fraction(f1))
            coarse = push(kernel, fine)
            assert mean(coarse) == mean(fine)
            assert mean(abs(x) for x in coarse) <= mean(abs(x) for x in fine)
            checks += 1
    kernel = ((Fraction(1, 4), Fraction(7, 4)),
              (Fraction(7, 4), Fraction(1, 4)))
    fine = (Fraction(3), Fraction(-1))
    coarse = push(kernel, fine)
    absolute = push(kernel, tuple(abs(x) for x in fine))
    negative = push(kernel, tuple(max(-x, 0) for x in fine))
    assert coarse == [Fraction(-1, 2), Fraction(5, 2)]
    assert mean(fine) == mean(coarse) == 1
    assert absolute == [Fraction(5, 4), Fraction(11, 4)]
    assert [n/a for n, a in zip(negative, absolute)] == [Fraction(7, 10), Fraction(1, 22)]
    return {
        "exhaustive_rational_push_checks": checks,
        "kernel": [[str(x) for x in row] for row in kernel],
        "signed_fine_values": [str(x) for x in fine],
        "signed_coarse_values": [str(x) for x in coarse],
        "positive_total_vacuum": str(mean(coarse)),
        "absolute_coarse_values": [str(x) for x in absolute],
        "negative_fractions": [str(n/a) for n, a in zip(negative, absolute)],
        "coarse_L1": str(mean(abs(x) for x in coarse)),
        "fine_L1": str(mean(abs(x) for x in fine)),
    }


def check_positive_calibration():
    kernel = ((Fraction(1, 4), Fraction(7, 4)),
              (Fraction(7, 4), Fraction(1, 4)))
    fine = (Fraction(9), Fraction(-1))
    coarse = push(kernel, fine)
    absolute = push(kernel, tuple(abs(x) for x in fine))
    negative = push(kernel, tuple(max(-x, 0) for x in fine))
    fractions = [n/a for n, a in zip(negative, absolute)]
    assert coarse == [Fraction(1, 4), Fraction(31, 4)]
    assert absolute == [Fraction(2), Fraction(8)]
    assert fractions == [Fraction(7, 16), Fraction(1, 64)]
    for h, ha, q in zip(coarse, absolute, fractions):
        assert h / ha == 1 - 2*q
    relative_ratio = (coarse[0]/coarse[1])/(absolute[0]/absolute[1])
    assert relative_ratio == (1-2*fractions[0])/(1-2*fractions[1]) == Fraction(4, 31)
    r = max(fractions)
    # Monotonicity of the logarithm turns these exact positive-rational
    # inequalities into the stated logarithmic bound, with no numerical logs.
    assert 1 - 2*r <= relative_ratio <= 1/(1-2*r)
    return {
        "signed_coarse_values": [str(x) for x in coarse],
        "negative_fractions": [str(x) for x in fractions],
        "r": str(r),
        "contrast_difference": "log(4/31)",
        "absolute_contrast_bound": "log(8)",
        "exact_comparison_before_monotone_log": ["1/8", "4/31", "8"],
    }


def check_response():
    values = [Fraction(i, 8) for i in range(-16, 17)]
    checks = 0
    for a, b in product(values, repeat=2):
        # F(d)=d+d^3-(a+a^3), G(d)=d+d^3-(b+b^3).
        assert a+a**3-(a+a**3) == b+b**3-(b+b**3) == 0
        delta = (a+a**3)-(b+b**3)
        assert delta == (a-b)*(1+a*a+a*b+b*b)
        assert a*a+a*b+b*b == (a+b/2)**2+3*b*b/4 >= 0
        assert abs(a-b) <= abs(delta)
        checks += 1
    return {
        "rational_root_pairs": checks,
        "response": "d+d^3-contrast",
        "gain_lower_bound": "1",
        "root_stability_bound_checked": "|a-b| <= |(a+a^3)-(b+b^3)|",
        "scope": "finite auxiliary scalar service, not Majorana activity membership",
    }


def pfaffian(matrix):
    if not matrix:
        return Fraction(1)
    assert len(matrix) % 2 == 0
    total = Fraction(0)
    for j in range(1, len(matrix)):
        keep = [k for k in range(len(matrix)) if k not in (0, j)]
        minor = [[matrix[k][ell] for ell in keep] for k in keep]
        total += (-1)**(j+1)*matrix[0][j]*pfaffian(minor)
    return total


def check_missing_hypotheses():
    trial = [Fraction(1), Fraction(1, 2), Fraction(1, 2)]
    actual = [Fraction(1), Fraction(1, 2), Fraction(1)]
    assert actual[:2] == trial[:2]
    assert actual[2]-trial[2] == Fraction(1, 2)
    # Exhaustively sum the signed product law through ten sites.
    products = []
    for v in range(11):
        fine = []
        for signs in product((Fraction(3), Fraction(-1)), repeat=v):
            value = Fraction(1)
            for sign in signs:
                value *= sign
            fine.append(value)
        assert mean(fine) == 1
        assert mean(abs(x) for x in fine) == 2**v
        products.append({"sites": v, "Z": "1", "Z_abs": str(2**v)})
    masses = [Fraction(i, 4) for i in range(-8, 9)]
    for mass in masses:
        assert pfaffian([[0, mass], [-mass, 0]]) == mass
        assert pfaffian([]) == 1
    return {
        "two_probe_equality": True,
        "third_configuration_mismatch": "1/2",
        "product_source_normalization": products,
        "saturated_complementary_minor_at_zero_vacuum": "1",
        "auxiliary_two_coordinate_mass_values_checked": len(masses),
        "scope": "counterexamples to generic implications, not Wilson counterexamples",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {
        "schema": 1,
        "task": "october-rg-inheritance-audit",
        "issue": 110,
        "arithmetic": "exact rational",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "signed_push": check_markov(),
        "positive_calibration": check_positive_calibration(),
        "response_stability": check_response(),
        "missing_hypotheses": check_missing_hypotheses(),
        "scope": "Finite controls plus the separately reviewed conditional proof; no full RG theorem.",
        "status": "PASS",
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "signed_push_checks": result["signed_push"]["exhaustive_rational_push_checks"],
        "root_pair_checks": result["response_stability"]["rational_root_pairs"],
        "product_law_checks": len(result["missing_hypotheses"]["product_source_normalization"]),
        "negative_calibration": result["signed_push"]["signed_coarse_values"][0],
        "output": str(args.output) if args.output else None,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
