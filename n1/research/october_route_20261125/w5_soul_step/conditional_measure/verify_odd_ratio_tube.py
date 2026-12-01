#!/usr/bin/env python3
"""Exact arithmetic controls for the printed odd-ratio complex tube.
This is a finite scalar constant check, not a Wilson matrix or analytic proof.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import json

def run():
    rows = []
    for L in (3, 5, 7, 9, 15, 27):
        endpoint_count = L**3 * sum(range(1, (L-1)//2+1))
        assert Fraction(endpoint_count) == Fraction(L**3*(L**2-1), 8)
        gamma = Fraction(1, 4*endpoint_count)
        epsilon = Fraction(1, 8*L**4*(L**2-1))
        assert epsilon == gamma / (16*L)
        assert 4*(L-1)*epsilon < Fraction(1, 2)
        exact_polynomial_error = 8*epsilon + (1+epsilon)**(4*(L-1))-1
        assert exact_polynomial_error <= gamma/2
        half_error = 8*(epsilon/2) + (1+epsilon/2)**(4*(L-1))-1
        assert half_error <= gamma/4
        contraction_square = 1-2*gamma**2/100+gamma**2/100
        assert contraction_square == 1-gamma**2/100
        rho = 1-gamma**2/400
        assert 0 < rho < 1
        assert (1-gamma**2/200)**2 >= contraction_square
        assert 1-gamma**2/200 + gamma**2/400 == rho
        grouping_cases = 0
        for B in range(2*L, 10*L+1):
            s = (2*B+1)//(4*L)
            assert s >= 1 and 2*L*s <= B
            grouping_cases += 1
        rows.append({
            "L": L,
            "B_L": endpoint_count,
            "mass_window_and_gamma": str(gamma),
            "inverse_bound": str(1/gamma),
            "full_oriented_link_radius": str(epsilon),
            "grouped_power_oriented_link_radius": str(epsilon/2),
            "one_minus_rho": str(1-rho),
            "exact_binomial_error_check": "passed",
            "grouping_integer_cases": grouping_cases,
        })
    assert rows[0]["mass_window_and_gamma"] == "1/108"
    assert rows[0]["full_oriented_link_radius"] == "1/5184"
    assert rows[0]["one_minus_rho"] == "1/4665600"
    return {
        "schema_version": 1,
        "result": "passed",
        "arithmetic": "Python fractions.Fraction; no floating-point tests",
        "finite_scope": "Six odd ratios and the listed finite grouping ranges. Exact scalar inequalities only.",
        "excluded_claims": [
            "No finite matrix ensemble or source projection is substituted for the analytic proof.",
            "These controls do not prove a physical calendar, later generated gap, or milestone completion."
        ],
        "rows": rows,
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(run(), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result, end="")

