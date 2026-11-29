#!/usr/bin/env python3
"""Exact algebra checks for the signed complete-current extension.

These checks verify constants, noncommutative identities, and absorption
arithmetic. They do not execute a gauge integral or prove the source-degree,
localization, reflection, or conditional-Haar arguments in the proof.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent


def constants_and_running_tail() -> dict:
    degree = 26
    original = Fraction(1, 2**254017) / (
        Fraction(9, 4)
        * 256
        * (12 * 2 ** (degree - 1))
        * (2 * degree + 1) ** 4
        * 225
        * 2**5
        * 14
    )
    denominator = 2**254056 * 3**5 * 5**2 * 7 * 53**4
    assert original == Fraction(1, denominator)
    assert 3**5 * 5**2 * 7 * 53**4 == 335542704525
    assert original < Fraction(1, 2592) < Fraction(1, 16)
    assert denominator**2 % 3 == 0
    vacuum = Fraction(1, 2**254017) / (
        Fraction(9, 4) * 256 * (12 * 2**23) * 49**4 * 225 * 2**5 * 14
    )
    ratio = original / vacuum
    assert ratio == Fraction(5764801, 31561924) < Fraction(1, 4)
    # Exact auxiliary inequalities used in the analytic N >= c_26^-2 tail.
    assert 3**5 < 256
    assert 2 * 16 + 4 < 256
    assert 5 * 256 > 8
    assert 25 * 256 == 6400 > 5200 == 8 * 650
    return {
        "name": "exact_c26_and_running_tail_constants",
        "status": "pass",
        "c26_denominator": "335542704525 * 2^254056",
        "sufficient_tail": "N >= c26^(-2), 3 divides N",
        "c26_over_c24": str(ratio),
        "tail_integer_divisible_by_three": True,
    }


def noncommutative_disk_identities() -> dict:
    mass = sp.Symbol("m", real=True)
    operator = sp.Symbol("D", commutative=False)
    adjoint = sp.Symbol("D_dagger", commutative=False)
    real_part = (operator + adjoint) / 2
    disk_slack = 16 - (mass + 4 - adjoint) * (mass + 4 - operator)
    assert sp.expand(
        disk_slack
        - (2 * (mass + 4) * real_part - adjoint * operator - mass * (mass + 8))
    ) == 0
    # All three terms on the right are positive on the stated negative tube.
    assert sp.expand(
        16 * real_part
        - adjoint * operator
        - (disk_slack + (mass + 8) * (real_part + mass) - 3 * mass * real_part)
    ) == 0
    scaled_inverse = sp.Symbol("B", commutative=False)
    inverse_adjoint = sp.Symbol("B_dagger", commutative=False)
    assert sp.expand(
        256
        - (inverse_adjoint - 16) * (scaled_inverse - 16)
        - (16 * (scaled_inverse + inverse_adjoint) - inverse_adjoint * scaled_inverse)
    ) == 0
    return {
        "name": "full_nonnormal_disk_and_inverse_disk_identities",
        "status": "pass",
        "normality_used": False,
        "negative_mass_good_field_coefficient": "1/16",
        "physical_contact_inverse_disk": "center 16, radius 16",
    }


def source_absorption_and_normalization() -> dict:
    u, eta = sp.symbols("u eta", positive=True)
    absorbed = (1 - eta) / 16 - 2 * eta / u
    assert sp.simplify(
        (sp.Rational(1, 16) - 2 * eta / (u * (1 - eta))) * (1 - eta)
        - absorbed
    ) == 0
    assert sp.simplify(
        absorbed.subs(eta, u**2 / 650)
        - (sp.Rational(1, 16) - u**2 / 10400 - u / 325)
    ) == 0
    minimum = Fraction(1, 16) - Fraction(1, 10400) - Fraction(1, 325)
    assert minimum == Fraction(617, 10400) > Fraction(1, 32)
    assert 1 - 2 * Fraction(1, 650) == Fraction(324, 325) > 0
    assert 2**31 * 32 == 2**36
    assert 2**36 * 4 == 2**38
    return {
        "name": "complete_source_absorption_and_physical_normalization",
        "status": "pass",
        "coefficient_before_relaxing": str(minimum),
        "coefficient_used": "1/32",
        "physical_contact_loss_at_eta_1_over_650": "324/325",
        "inverse_bound_uses_absolute_contact_directly": True,
        "running_inverse_coefficient": "exp(1) pi 2^38 49^4 log(N) / 3",
    }


def verify_immutable_sources() -> list[dict]:
    registry = json.loads((HERE / "source_registry.json").read_text())
    checked = []
    for source in registry["immutable_sources"]:
        data = (HERE / source["local_path"]).read_bytes()
        assert len(data) == source["bytes"]
        assert hashlib.sha256(data).hexdigest() == source["sha256"]
        checked.append({"local_path": source["local_path"], "status": "pass"})
    return checked


def main() -> None:
    groups = [
        constants_and_running_tail(),
        noncommutative_disk_identities(),
        source_absorption_and_normalization(),
    ]
    result = {
        "input_commit": "a1045ef91d6461db42e1b38ee3d5e332fe348456",
        "exact_mathematical_check_groups": len(groups),
        "groups": groups,
        "immutable_source_integrity": verify_immutable_sources(),
        "full_interacting_integral_executed": False,
        "separated_current_comparison_proved": False,
        "new_credit_asserted": False,
    }
    print(json.dumps(result, indent=2) + "\n", end="")


if __name__ == "__main__":
    main()
