#!/usr/bin/env python3
"""Exact algebra checks for the complete-current logarithmic bound.

Three grouped finite checks. No physical integral or finite replacement
of the physical lattice is evaluated. Analytic domains and spatial
symmetry are proved in the companion manuscript, not inferred here.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import sympy as sp


def require(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def logarithm_interval(value, terms=80):
    """Rigorous rational enclosure of log(value), with positive value."""
    value = Fraction(value)
    require(value > 0, "logarithm argument is positive")
    exponent = 0
    while value >= 2:
        value /= 2
        exponent += 1
    while value < 1:
        value *= 2
        exponent -= 1

    def unit_interval(number):
        z = (number - 1) / (number + 1)
        lower = 2 * sum((z ** (2*k+1) / (2*k+1)
                         for k in range(terms)), Fraction())
        tail = 2*z ** (2*terms+1) / ((2*terms+1)*(1-z*z))
        return lower, lower+tail

    lower, upper = unit_interval(value)
    log_two_lower, log_two_upper = unit_interval(Fraction(2))
    if exponent >= 0:
        return (lower+exponent*log_two_lower,
                upper+exponent*log_two_upper)
    return (lower+exponent*log_two_upper,
            upper+exponent*log_two_lower)


def squared_norm(matrix):
    return sp.trace(matrix.conjugate().T * matrix)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    registry = json.loads(
        (Path(__file__).parent/"source_registry.json").read_text())
    source_checks = []
    for item in registry["sources"]:
        data = (arguments.repo_root/item["path"]).read_bytes()
        sha256 = hashlib.sha256(data).hexdigest()
        git_blob = hashlib.sha1(
            b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        require(sha256 == item["sha256"], "source SHA-256")
        require(git_blob == item["git_blob_sha"], "source Git blob")
        source_checks.append({"path": item["path"], "passed": True})

    groups = []
    n, beta, j = sp.symbols("n beta j", positive=True)
    exact_difference = (
        9*n*(n+1)*(2*beta+n+2)
        -4*(n+2)**2*(beta+n))
    positive_polynomial = (
        (n-1)*(14*n+16)*beta+n*(n+2)*(5*n+1))
    require(sp.expand(exact_difference-positive_polynomial) == 0,
            "full coefficient identity")
    shifted = sp.Poly(sp.expand(positive_polynomial.subs(n, j+1)),
                      beta, j)
    require(all(coefficient > 0 for coefficient in shifted.coeffs()),
            "n>=1 coefficient positivity")
    r = sp.symbols("r", positive=True)
    require(sp.expand((r+1)**2-(4+(r*r-1))-2*(r-1)) == 0,
            "squared-root denominator remainder")
    require(sp.simplify(
        4/beta**2-8/(beta*(2*beta+2))-4/(beta**2*(beta+1))) == 0,
        "n=0 residual")
    groups.append({
        "name": "Complete coefficient inequality including n=0",
        "passed": True,
        "analytic_scope": "Exact nonnegative polynomial for every n>=1 and beta>0",
        "residual": str(positive_polynomial),
    })

    # A full noncommuting finite matrix identity fixture, not a physical
    # lattice, representation regulator, or source replacement.
    rotation = sp.Matrix([[sp.Rational(3,5), -sp.Rational(4,5)],
                          [sp.Rational(4,5), sp.Rational(3,5)]])
    kinetic = sp.diag(sp.Rational(1,2), 1)
    transfer = rotation * sp.diag(sp.Rational(1,16),
                                 sp.Rational(1,4)) * rotation.T
    transfer_log_over_log_two = rotation * sp.diag(4, 2) * rotation.T
    kinetic_log_over_log_two = sp.diag(1, 0)
    require(transfer*kinetic != kinetic*transfer,
            "fixture is noncommuting")
    order_difference = kinetic-transfer
    log_order_difference = (
        transfer_log_over_log_two-kinetic_log_over_log_two)
    require(order_difference[0,0] > 0 and order_difference.det() > 0,
            "strict transfer order")
    require(log_order_difference[0,0] > 0
            and log_order_difference.det() > 0,
            "exact logarithm order")
    marks = [
        sp.Matrix([[1,2],[3,4]]),
        sp.Matrix([[0,-1],[1,2]]),
        sp.Matrix([[2,0],[-1,1]]),
        sp.Matrix([[1,1],[-2,0]]),
    ]
    period, separation = 36, 12
    left = (separation-4)//2
    right = (period-separation-4)//2
    short = [mark*transfer**right for mark in marks]
    long = [transfer**left*column for column in short]
    short_norm = sum(squared_norm(column) for column in short)
    long_norm = sum(squared_norm(column) for column in long)
    log_moment_over_log_two = sum(
        sp.trace(column.T*transfer_log_over_log_two*column)
        for column in long)/long_norm
    ratio = Fraction(short_norm/long_norm)
    ratio_log_lower, _ = logarithm_interval(ratio)
    _, log_two_upper = logarithm_interval(Fraction(2))
    jensen_margin = (
        ratio_log_lower
        -(separation-4)*Fraction(log_moment_over_log_two)*log_two_upper)
    require(jensen_margin > 0, "strict source-weighted Jensen enclosure")
    groups.append({
        "name": "Noncommuting logarithm order and complete four-row Jensen identity",
        "passed": True,
        "fixture_scope": "All entries of a full two-dimensional operator example; not a physical lattice",
        "kinetic_transfer_order_determinant": str(order_difference.det()),
        "logarithm_order_determinant_divided_by_log_two_squared":
            str(log_order_difference.det()),
        "source_rows": len(marks),
        "left_power": left,
        "right_power": right,
        "jensen_exponent": separation-4,
        "strict_Jensen_certified_with_rational_log_enclosures": True,
    })

    scale = sp.Rational(7)
    scaled_short = [mark*(scale*transfer)**right for mark in marks]
    scaled_long = [(scale*transfer)**left*column
                   for column in scaled_short]
    scaled_ratio = (
        sum(squared_norm(column) for column in scaled_short)
        /sum(squared_norm(column) for column in scaled_long))
    require(sp.simplify(scaled_ratio*scale**(separation-4)
                        -short_norm/long_norm) == 0,
            "complete source ratio under scalar transfer normalization")
    N, K_0 = sp.symbols("N K_0", positive=True)
    require(sp.simplify(9/(3*N**3*beta)*N**3-3/beta) == 0,
            "exact volume cancellation")
    require(sp.simplify(4/(4*sp.log(N)/K_0)**2
                        -K_0**2/(4*sp.log(N)**2)) == 0,
            "running-coupling first coefficient")
    require(sp.simplify(3/(4*sp.log(N)/K_0)
                        -3*K_0/(4*sp.log(N))) == 0,
            "running-coupling second coefficient")
    groups.append({
        "name": "Physical column normalization, spatial volume, and exact running coefficients",
        "passed": True,
        "volume_factor": "9/(3 N^3 beta) times N^3 = 3/beta",
        "running_coefficients": ["K_0^2/(4 log(N)^2)",
                                 "3 K_0/(4 log(N))"],
    })

    result = {
        "input_commit": registry["input_commit"],
        "author": "ChatGPT, GPT-6 Astra Pro, /root/full_differential_4050",
        "human_operator": "Li Botao",
        "primary_grouped_checks": len(groups),
        "groups": groups,
        "source_provenance_checks_not_counted_as_primary": source_checks,
        "all_passed": True,
        "physical_N36_integral_executed": False,
        "cutoff_uniform_source_ratio_or_full_Ward_bound_proved_by_program": False,
    }
    arguments.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
