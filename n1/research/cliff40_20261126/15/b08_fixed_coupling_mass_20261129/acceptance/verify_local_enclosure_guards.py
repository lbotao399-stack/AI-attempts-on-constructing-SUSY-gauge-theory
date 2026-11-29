#!/usr/bin/env python3
"""Independent boundary replay; auxiliary inputs are not physical anchors."""

from fractions import Fraction
from pathlib import Path
import importlib.util
import json
import sys


def main():
    sys.dont_write_bytecode = True
    packet = Path(__file__).resolve().parents[1]
    spec = importlib.util.spec_from_file_location(
        "fixed_coupling_bounds_reviewed", packet / "verify_fixed_coupling_bounds.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    checked = []

    def check(name, condition):
        assert condition, name
        checked.append(name)

    def rejection(name, exception, function):
        try:
            function()
        except exception:
            checked.append(name)
        else:
            raise AssertionError(name)

    period, mass, radius = 36, Fraction(0), Fraction(1, 10**80)
    bounds = module.complete_majorants(period, mass, radius)
    zero = (Fraction(0), Fraction(0))
    one = (Fraction(1), Fraction(1))
    positive_determinant = (Fraction(2), Fraction(3))

    def imply(numerator=zero, raw_slope=one,
              determinant=positive_determinant, **keywords):
        return module.enclosure_implications(
            period, mass, radius, numerator, raw_slope, determinant, **keywords)

    equality_slope = bounds["quadratic_remainder"] / radius
    root_equality = imply(raw_slope=(equality_slope, equality_slope))
    check("zero Taylor margin is rejected",
          root_equality["taylor_margin"] == 0
          and not root_equality["conditional_regular_bracket"])

    variation = bounds["variation"]
    determinant_equality = imply(determinant=(variation, variation))
    check("zero determinant margin is rejected",
          determinant_equality["determinant_margin"] == 0
          and not determinant_equality["conditional_regular_bracket"])

    crossing = imply(raw_slope=(Fraction(-1), Fraction(1)))
    check("slope interval containing zero cannot supply a bracket",
          not crossing["conditional_regular_bracket"])

    negative_determinant = imply(determinant=(Fraction(-3), Fraction(-2)))
    check("negative determinant sign is admissible when its modulus is separated",
          negative_determinant["conditional_regular_bracket"])

    weak_slope = Fraction(3, 2) * equality_slope
    no_stability = imply(raw_slope=(weak_slope, weak_slope))
    check("root implication does not require slope stability",
          no_stability["conditional_regular_bracket"]
          and no_stability["optional_stable_slope_margin"] < 0)

    zero_radius = module.enclosure_implications(
        period, mass, Fraction(0), zero, zero, one,
        trial_shift=Fraction(0), eta=Fraction(1))
    check("zero-radius bracket is rejected but an exact regular residual is allowed",
          not zero_radius["conditional_regular_bracket"]
          and zero_radius["conditional_regular_residual"]
          and zero_radius["scaled_residual_upper"] == 0)

    threshold = Fraction(1, period)
    residual_equality = imply(
        numerator=(threshold / period, threshold / period), raw_slope=zero,
        determinant=one, trial_shift=Fraction(0), eta=threshold)
    check("residual equality is rejected by the strict threshold",
          not residual_equality["conditional_regular_residual"]
          and residual_equality["scaled_residual_upper"] == threshold)

    small_residual = imply(
        numerator=(threshold / (2 * period), threshold / (2 * period)),
        raw_slope=zero, determinant=one,
        trial_shift=Fraction(0), eta=threshold)
    check("nonzero regular residual can be certified without any slope sign",
          small_residual["conditional_regular_residual"]
          and not small_residual["conditional_regular_bracket"])

    rejection("exact geometric denominator zero is rejected", ValueError,
              lambda: module.scalar_majorants(12, Fraction(1), Fraction(2, 11)))
    rejection("negative radius is rejected", AssertionError,
              lambda: module.scalar_majorants(12, Fraction(1), Fraction(-1)))
    rejection("nonpositive balance scale is rejected", AssertionError,
              lambda: module.scalar_majorants(12, Fraction(0), Fraction(0)))
    rejection("period below the original cutoff is rejected", AssertionError,
              lambda: module.complete_budget(33, Fraction(0)))
    rejection("period outside the original divisibility class is rejected", AssertionError,
              lambda: module.complete_budget(37, Fraction(0)))
    rejection("base mass outside the cap is rejected", AssertionError,
              lambda: module.complete_budget(36, module.CAP + radius))
    rejection("bracket protruding outside the cap is rejected", AssertionError,
              lambda: module.enclosure_implications(
                  period, module.CAP, radius, zero, one, positive_determinant))
    rejection("trial shift outside the proposed radius is rejected", AssertionError,
              lambda: imply(trial_shift=2 * radius, eta=Fraction(1)))
    rejection("nonpositive residual threshold is rejected", AssertionError,
              lambda: imply(trial_shift=Fraction(0), eta=Fraction(0)))
    rejection("reversed input interval is rejected", AssertionError,
              lambda: imply(numerator=(Fraction(1), Fraction(0))))

    for result in (root_equality, determinant_equality, crossing,
                   negative_determinant, no_stability, zero_radius,
                   residual_equality, small_residual):
        assert result["physical_candidate_verified"] is False
    check("all auxiliary outcomes retain physical_candidate_verified=false", True)

    output = {
        "passed": True,
        "scope": "Independent strict-boundary replay of the supplied conditional arithmetic.",
        "boundary_cases": checked,
        "count_as_additional_scientific_groups": False,
        "physical_integrals_evaluated": False,
        "physical_candidate_verified": False,
        "score_increment": "0",
    }
    destination = Path(__file__).with_name("local_enclosure_guard_checks.json")
    destination.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
