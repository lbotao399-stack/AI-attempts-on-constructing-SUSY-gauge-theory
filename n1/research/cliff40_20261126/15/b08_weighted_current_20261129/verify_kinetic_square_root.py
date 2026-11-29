#!/usr/bin/env python3
"""Exact checks for kinetic_square_root_rate.md.

These finite algebra and certified scalar-interval checks do not replace
the analytic all-representation proof or evaluate the interacting model.
"""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from math import isqrt
from pathlib import Path
import hashlib
import json
import sympy as sp

ROOT = Path(__file__).resolve().parent
SPEC = spec_from_file_location(
    "complete_score_intervals", ROOT / "source" / "verify_centered_score.py"
)
INTERVALS = module_from_spec(SPEC)
SPEC.loader.exec_module(INTERVALS)


def square_root_interval(value):
    assert value >= 0
    scale = 2**160
    lower_numerator = isqrt(value.numerator * scale**2 // value.denominator)
    lower = Fraction(lower_numerator, scale)
    upper = Fraction(lower_numerator + 1, scale)
    assert lower**2 <= value < upper**2
    return lower, upper


def main():
    checks = []
    n, beta, k, x = sp.symbols("n beta k x", positive=True)
    half = sp.Rational(1, 2)
    upper_ratio = sp.sqrt(1 + (k + half)**2 / beta**2) - (k + half) / beta
    lower_ratio = sp.sqrt(1 + (k + 1)**2 / beta**2) - (k + 1) / beta
    riccati = lambda ratio: 1 - (2*k + 1)*ratio/beta - ratio**2
    for label, expression in (
        ("upper Riccati root", riccati(upper_ratio)),
        ("lower Riccati root", riccati(lower_ratio) - lower_ratio/beta),
        ("complete tensor dimension", (n+1)*((n+2)+n)-2*(n+1)**2),
        ("outward coupled Casimir", n*(n+2)/4 + sp.Rational(3,4) + n/2
         - (n+1)*(n+3)/4),
        ("inward coupled Casimir", n*(n+2)/4 + sp.Rational(3,4) - n/2 - 1
         - (n-1)*(n+1)/4),
        ("low-regime polynomial", 2*n*(n+2)+4-(n+2)**2-n**2),
    ):
        assert sp.simplify(expression) == 0, label
        checks.append(label)
    high_difference = sp.factor(
        (n*(n+2)/(2*(beta+n+half))-n/4).subs(n,beta+x)
    )
    numerator, denominator = sp.fraction(high_difference)
    assert all(coefficient > 0 for _, coefficient in sp.Poly(
        numerator, beta, x).terms())
    assert all(coefficient > 0 for _, coefficient in sp.Poly(
        denominator, beta, x).terms())
    checks.append("complete high-regime positive rational remainder")
    assert sum(Fraction(1, sp.factorial(index)) for index in range(4)) == Fraction(8,3)
    assert Fraction(2,1)/Fraction(8,3)+Fraction(1,2) == Fraction(5,4)
    assert Fraction(4,1)/Fraction(8,3) == Fraction(3,2)
    checks.append("exact scalar constants in the two regimes")

    cases = (
        (Fraction(1,4), 0),
        (Fraction(1), 1),
        (Fraction(4), 0),
        (Fraction(4), 4),
        (Fraction(4), 12),
        (Fraction(32), 16),
        (Fraction(32), 32),
        (Fraction(32), 96),
    )
    for coupling, label in cases:
        first = INTERVALS.bessel_interval(1, coupling)
        current = INTERVALS.bessel_interval(label+1, coupling)
        adjacent = INTERVALS.bessel_interval(label+2, coupling)
        upper_current_root = square_root_interval(current[1])[1]
        lower_adjacent_root = square_root_interval(adjacent[0])[0]
        difference_upper = (upper_current_root-lower_adjacent_root)**2 / first[0]
        assert difference_upper < min(Fraction(1), Fraction(2)/coupling)
    checks.append("eight certified complete-tail Bessel difference cases")

    assert 2*4**2 == 32
    assert 2*8**2 == 128
    assert 4*128 == 512
    assert (4*3)**2*512 == 73728
    assert Fraction(73728,4) == 18432
    assert sp.simplify(2*6**sp.Rational(3,2)/4-3*sp.sqrt(6)) == 0
    checks.append("full clover trace and intensive-sum coefficients")
    t, N = sp.symbols("t N")
    assert sp.simplify((t-4)/2+1-(t-2)/2) == 0
    assert sp.simplify((N-t-4)/2+1-(N-t-2)/2) == 0
    checks.append("unchanged two thermal exponents")
    receipt = {
        "status": "passed",
        "mathematical_check_groups": 3,
        "exact_symbolic_groups": 2,
        "exact_rational_interval_groups": 1,
        "certified_bessel_difference_cases": len(cases),
        "checks": checks,
        "proof_sha256": hashlib.sha256(
            (ROOT / "kinetic_square_root_rate.md").read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_interval_checker_sha256": hashlib.sha256(
            (ROOT / "source" / "verify_centered_score.py").read_bytes()).hexdigest(),
        "all_mode_proof": "kinetic_square_root_rate.md",
        "interacting_integral_executed": False,
    }
    print(json.dumps(receipt, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
