#!/usr/bin/env python3
"""Exact scalar checks for the complete-current connected beta average.

This checks the finite algebra and constants stated in the accompanying
analytic proof. It does not evaluate the Wilson integral, prove the
imported operator inequalities, or bound the pointwise Ward remainder.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from math import factorial
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
TASK = HERE.parents[1]
INPUTS = {
    "b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md":
        "1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc",
    "b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md":
        "675fe555c77377c710eef97c4bc7df5d76ff14d8eacb27fd498b79137e8a0b49",
    "b08_relative_ordered_20261129/symbol/complete_ordered_source_tangent.md":
        "ebeca269f783c3f185cd5085aded9ae3bfa1e7c85bc5e4e5649f5a28e495e2dd",
}


def equal(left: sp.Expr, right: sp.Expr) -> None:
    assert sp.simplify(left - right) == 0, (left, right)


def check_haar_and_partition_constants() -> dict:
    beta = sp.symbols("beta", positive=True)
    N = sp.symbols("N", integer=True, positive=True)
    haar = 8 / (3 * sp.pi**3) * (1 / (4 * sp.sqrt(beta)))**3
    equal(haar, 1 / (24 * sp.pi**3 * beta**sp.Rational(3, 2)))
    # The strict rational bounds supporting the elementary logarithms.
    assert 3 * Fraction(22, 7)**3 / 8 < 12
    assert sum(Fraction(3**k, factorial(k)) for k in range(4)) > 12
    assert 24 * Fraction(22, 7)**3 < 768
    assert sum(Fraction(7**k, factorial(k)) for k in range(9)) > 768
    # All 3N^3 spatial plaquettes and all 3N^3 links remain.
    equal(3 * N**3 * sp.Rational(1, 2) + 24 * N**3,
          sp.Rational(51, 2) * N**3)
    equal(3 * N**3 * sp.Rational(3, 2), sp.Rational(9, 2) * N**3)
    equal(sp.Rational(51, 2) + 3 * 7, sp.Rational(93, 2))
    # Trace dimension: 2^(6N^3), full density <= exp(36N^3).
    assert 36 + 6 == 42
    equal(42 - 18 + 3 * sp.Rational(7, 2), sp.Rational(69, 2))
    equal(3 * sp.Rational(3, 2), sp.Rational(9, 2))
    return {
        "passed": True,
        "haar_ball_coefficient": "1/(24*pi^3*beta^(3/2))",
        "partition_lower_constant": "93/2",
        "partition_upper_constant": "69/2",
    }


def check_complete_current_normalization() -> dict:
    N, t = sp.symbols("N t", positive=True)
    u = sp.symbols("u", nonnegative=True)
    # Retain each original half arc and the two-step mark.
    equal(2 * ((t - 2) / 2 + (N - t - 2) / 2), N - 4)
    equal(((t - 2) / 2 + 2 + (N - t - 2) / 2), N / 2)
    equal(((N - t - 2) / 2).subs(N, 3 * t), t - 1)
    assert ((t - 2) / 2).subs(t, 12) == 5
    assert ((3 * t - t - 2) / 2).subs(t, 12) == 11
    # Exponent retained from the imported normalized moment.
    assert 2048 * 2**32 == 2**43
    assert 2 * (36 + 512) == 1096
    equal(3 * N**3 * (N - 4) - 3 * N**4, -12 * N**3)
    assert 12 * Fraction(7, 2) == 42
    assert 12 * Fraction(3, 2) == 18
    assert 1096 + 42 == 1138
    equal(sp.Rational(93, 2) + 36, sp.Rational(165, 2))
    equal(sp.Rational(165, 2) + sp.Rational(1138, 36),
          sp.Rational(1027, 9))
    assert sp.Rational(1027, 9) < 2**7
    # Uniform upper comparison for every N>=36, not a finite-N sample.
    equal((2 * N * (2**7 - sp.Rational(165, 2) - 1138 / N)),
          91 * N - 2276)
    equal((91 * N - 2276).subs(N, 36 + u), 1000 + 91 * u)
    # Exact lower-bound coefficient including the original N^-3.
    equal(4 * 36 + sp.Rational(69, 2) + 1, sp.Rational(359, 2))
    assert sp.Integer(2)**31 + sp.Rational(359, 2) < sp.Integer(2)**45
    equal(2**43 * N - (2**31 + sp.Rational(359, 2) + 2**43 * (N - 4)),
          sp.Integer(2)**45 - sp.Integer(2)**31 - sp.Rational(359, 2))
    return {
        "passed": True,
        "current_log_lower_constant": str(2**43),
        "current_log_upper_constant": str(2**7),
        "original_arc_power_sum": "N-4",
        "uniform_N_domain": "N>=36",
    }


def check_signed_average_and_running_substitutions() -> dict:
    beta = sp.symbols("beta", positive=True)
    x = sp.symbols("x", positive=True)
    # x is log N for these exact scalar substitutions, not a new
    # physical source or an independent parameter in the theorem.
    constant = sp.Integer(2)**43 + sp.Integer(2)**7
    wide = constant * (1 + sp.log(1 + 2 * beta)) / (6 * beta)
    narrow = constant * (1 + sp.log(1 + beta + sp.sqrt(beta))) / (6 * sp.sqrt(beta))
    equal(wide.subs(beta, 4 * x),
          constant * (1 + sp.log(1 + 8 * x)) / (24 * x))
    equal(narrow.subs(beta, 4 * x),
          constant * (1 + sp.log(1 + 4 * x + 2 * sp.sqrt(x)))
          / (12 * sp.sqrt(x)))
    equal((sp.sqrt(beta) / beta).subs(beta, 4 * x), 1 / (2 * sp.sqrt(x)))
    assert sp.limit(wide.subs(beta, 4 * x), x, sp.oo) == 0
    assert sp.limit(narrow.subs(beta, 4 * x), x, sp.oo) == 0
    # The two possible endpoint differences have different upper/lower
    # constants; using their sum (rather than twice the larger) is exact.
    lower_log, upper_log = sp.symbols("lower_log upper_log", positive=True)
    first = sp.Integer(2)**7 * upper_log + sp.Integer(2)**43 * lower_log
    second = sp.Integer(2)**43 * upper_log + sp.Integer(2)**7 * lower_log
    equal(constant * upper_log - first,
          sp.Integer(2)**43 * (upper_log - lower_log))
    equal(constant * upper_log - second,
          sp.Integer(2)**7 * (upper_log - lower_log))
    return {
        "passed": True,
        "signed_average_constant": str(constant),
        "doubling_window_limit": "0",
        "shrinking_relative_window_limit": "0",
        "absolute_value_inside_integral": False,
        "pointwise_bound_inferred": False,
    }


def main() -> None:
    for relative, expected in INPUTS.items():
        actual = hashlib.sha256((TASK / relative).read_bytes()).hexdigest()
        assert actual == expected, (relative, expected, actual)
    groups = {
        "haar_and_partition_constants": check_haar_and_partition_constants(),
        "complete_current_normalization": check_complete_current_normalization(),
        "signed_average_and_running_substitutions": check_signed_average_and_running_substitutions(),
    }
    receipt = {
        "input_commit": "2ba2f6970e4f4ab87f25911f5f1dcb94287b9151",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/connected_thermal",
        "groups": groups,
        "exact_check_groups": len(groups),
        "source_sha256": INPUTS,
        "pointwise_electric_Ward_bound_proved": False,
        "full_gauge_integral_executed": False,
        "score_increment": "0",
    }
    output = HERE / "signed_connected_beta_average_checks.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
