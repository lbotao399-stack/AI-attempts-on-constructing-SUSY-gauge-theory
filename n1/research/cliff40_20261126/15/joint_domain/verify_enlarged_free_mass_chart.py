#!/usr/bin/env python3
"""Exact finite controls for enlarged_free_mass_chart.md; no uniformity claim."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

import sympy as s


def exact_assert(value, label):
    if value is not True:
        raise AssertionError(label)


def zero_matrix(matrix):
    return all(s.simplify(value) == 0 for value in matrix)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    f = Fraction
    checks = {}
    margins = {
        "far_mass_neumann_using_pi_upper": (f(44, 889), f(1, 16)),
        "far_mass_covariance_change": (f(320, 1905), f(1, 5)),
        "far_complex_neumann": (f(12661, 227584), f(1, 2)),
        "far_inverse_bound": (f(1, 8), f(16369, 122880)),
        "near_centered_weight": (f(1050625, 12570624), f(1, 11)),
        "near_all_other_weights": (f(94, 1023), f(1, 10)),
        "near_other_alias_neumann": (f(1151, 195072), f(1, 3)),
        "near_full_A": (f(396667, 390017), f(33, 32)),
        "near_full_bracket": (f(4633, 7040), f(2, 3)),
        "near_full_D": (f(99, 32), f(4)),
        "original_cap_after_three": (f(3, 2591), f(1, 64)),
        "all_bare_symbol_bound": (f(8) + f(1, 512) + f(1, 64), f(9)),
    }
    for name, (left, right) in margins.items():
        exact_assert(left < right, name)
        checks[name] = {"left": str(left), "right": str(right), "strict": True}

    moment_checks = []
    for b in (3, 5, 9, 27):
        coordinates = range(-(b - 1) // 2, (b - 1) // 2 + 1)
        weights = {}
        for first in coordinates:
            for second in coordinates:
                weights[first + second] = weights.get(first + second, 0) + 1
        mean = sum(f(t * count, b**3) for t, count in weights.items())
        second_moment = sum(f(t*t * count, b**4) for t, count in weights.items())
        exact_assert(mean == 0, "centered box mean")
        exact_assert(second_moment == f(b*b-1, 6*b*b), "centered box second moment")
        # The full alias sum annihilates every Fourier frequency not divisible
        # by b. Here |first+second|<b, so only frequency zero survives.
        surviving = {t: f(count, b) for t, count in weights.items() if t % b == 0}
        exact_assert(surviving == {0: f(1)}, "complete alias orthogonality")
        moment_checks.append({"b": b, "second_moment": str(second_moment),
                              "complete_alias_sum": "1"})

    b, L, m = s.symbols("b L m")
    original_mass = m / (b - (b-1)*m/2)
    next_mass = L*m/(1+(L-1)*m/2)
    composed_original_mass = next_mass/(b*L-(b*L-1)*next_mass/2)
    exact_assert(s.factor(composed_original_mass-original_mass) == 0, "full mass coordinate")
    exact_assert(s.factor((1-1/(b*L))/2 - (1-1/L)/2 - (1-1/b)/(2*L)) == 0,
                 "complete contact composition")
    radius = s.Rational(2)/(129*L-1)
    exact_assert(s.factor(L*radius/(1-(L-1)*radius/2)-s.Rational(1,64)) == 0,
                 "exact next disk radius")

    I2 = s.eye(2)
    pauli = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-s.I],[s.I,0]]),
             s.diag(1,-1)]
    gamma = [s.kronecker_product(pauli[2], I2)] + [
        -s.kronecker_product(pauli[1], p) for p in pauli]
    for mu in range(4):
        for nu in range(4):
            exact_assert(zero_matrix(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                                    -(2 if mu == nu else 0)*s.eye(4)), "Clifford relation")

    # Full b=3, four-dimensional corner: all 81 weights are nonzero.
    # Fine momenta are -pi/3, pi/3 and pi, with no component discarded.
    angles = {-1: (-s.sqrt(3)/2, s.Rational(1,2), s.Rational(4,9)),
               0: (s.sqrt(3)/2, s.Rational(1,2), s.Rational(4,9)),
               1: (s.Integer(0), s.Integer(-1), s.Rational(1,9))}
    full_alias_controls = []
    for mass in (s.Rational(-1,64), s.Integer(0), s.Rational(1,64), s.I/64):
        mu_b = mass/(3-mass)
        covariance = s.eye(4)/3
        weight_sum = s.Integer(0)
        kept = 0
        first_inverse = None
        first_wilson = None
        for alias in itertools.product((-1,0,1), repeat=4):
            sine = [angles[ell][0] for ell in alias]
            cosine = [angles[ell][1] for ell in alias]
            weight = s.prod(angles[ell][2] for ell in alias)
            wilson_scalar = sum(1-value for value in cosine)+mu_b
            kinetic = sum((gamma[k]*sine[k] for k in range(4)), s.zeros(4))
            inverse = (wilson_scalar*s.eye(4)-s.I*kinetic)/(wilson_scalar**2+sum(v*v for v in sine))
            covariance += weight*inverse/3
            weight_sum += weight
            kept += int(weight != 0)
            if first_inverse is None:
                first_inverse = inverse
                first_wilson = wilson_scalar*s.eye(4)+s.I*kinetic
        covariance = covariance.applyfunc(s.simplify)
        exact_assert(weight_sum == 1 and kept == 81, "all81 alias weights")
        exact_assert(zero_matrix(first_wilson*first_inverse-s.eye(4)), "complete Wilson inverse")
        # Reflection pairing at this momentum yields a scalar only AFTER
        # summing the full list; it is not substituted for the full list.
        exact_assert(zero_matrix(covariance-covariance[0,0]*s.eye(4)), "full corner parity")
        full_covariance = s.kronecker_product(s.eye(3), covariance)
        full_dirac = s.kronecker_product(s.eye(3), s.eye(4)/covariance[0,0])
        exact_assert(zero_matrix(full_covariance*full_dirac-s.eye(12)), "complete color-spin inverse")
        full_alias_controls.append({"b": 3, "mass": str(mass), "aliases_retained": kept,
                                    "spin_color_dimension": 12,
                                    "covariance_scalar_exact": str(covariance[0,0])})

    # An exact near-zero control at imaginary momentum in just the time
    # coordinate. All 81 aliases are enumerated; weights in the other
    # directions vanish by their exact average, not by a truncation rule.
    # p0=i*3*log(t), with t=1+2^-30, is strictly in the proved tube because
    # 3*log(t)<3/2^30<1/(2^18*pi^2), using pi^2<10.
    t = s.Rational(2**30+1, 2**30)
    exact_assert(f(3,2**30) < f(1,10*2**18), "near test lies in tube")
    roots = {-1: (-1-s.I*s.sqrt(3))/2, 0: s.Integer(1), 1: (-1+s.I*s.sqrt(3))/2}
    mass = s.Rational(-1,128)
    mu_b = mass/(3-mass)
    covariance = s.eye(4)/3
    zero_weight = None
    zero_A = None
    nonzero_alias_part = s.eye(4)/3
    nonzero_weight_count = 0
    for alias in itertools.product((-1,0,1), repeat=4):
        weight = s.Integer(1)
        sine = []
        cosine = []
        for axis, ell in enumerate(alias):
            exponential = roots[ell]/t if axis == 0 else roots[ell]
            cosine.append(s.simplify((exponential+1/exponential)/2))
            sine.append(s.simplify((exponential-1/exponential)/(2*s.I)))
            weight *= s.simplify(((1/exponential+1+exponential)/3)**2)
        weight = s.simplify(weight)
        wilson_scalar = s.simplify(sum(1-value for value in cosine)+mu_b)
        kinetic = sum((gamma[k]*sine[k] for k in range(4)), s.zeros(4))
        wilson = wilson_scalar*s.eye(4)+s.I*kinetic
        if alias == (0,0,0,0):
            zero_weight, zero_A = weight, 3*wilson
        if weight != 0:
            nonzero_weight_count += 1
            inverse = (wilson_scalar*s.eye(4)-s.I*kinetic)/(wilson_scalar**2+sum(v*v for v in sine))
            covariance += weight*inverse/3
            if alias != (0,0,0,0):
                nonzero_alias_part += weight*inverse/3
    covariance = covariance.applyfunc(s.simplify)
    nonzero_alias_part = nonzero_alias_part.applyfunc(s.simplify)
    bracket = (zero_weight*s.eye(4)+zero_A*nonzero_alias_part).applyfunc(s.simplify)
    continued = (bracket.inv()*zero_A).applyfunc(s.simplify)
    exact_assert(zero_matrix(covariance*continued-s.eye(4)), "complete continued near matrix")
    exact_assert(nonzero_weight_count == 3, "only exact zero weights disappear")
    wrong_bracket = (zero_weight*s.eye(4)+zero_A*(nonzero_alias_part-s.eye(4)/3)).applyfunc(s.simplify)
    wrong = (wrong_bracket.inv()*zero_A).applyfunc(s.simplify)
    exact_assert(not zero_matrix(covariance*wrong-s.eye(4)), "contact deletion negative control")
    near_matrix_digest = hashlib.sha256(str(continued).encode()).hexdigest()

    report = {
        "status": "passed", "arithmetic": "exact integers, rationals and quadratic algebraic numbers",
        "uniformity": "the finite program does not prove the analytic uniformity theorem",
        "rational_margins": checks, "centered_box_controls": moment_checks,
        "mass_and_contact_composition": "exact symbolic identities passed",
        "full_alias_controls": full_alias_controls,
        "near_physical_zero_control": {"all_aliases_enumerated": 81,
            "nonzero_weights": 3, "mass": str(mass), "t_exact": str(t),
            "full_spinor_matrix_sha256": near_matrix_digest,
            "contact_deletion_detected": True},
        "source_scope": "matrix identities; no physical interacting gauge integral or source norm is certified",
    }
    output = Path(__file__).with_name("enlarged_free_mass_chart_certificate.json")
    if args.write:
        output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    else:
        expected = json.loads(output.read_text())
        exact_assert(report == expected, "frozen certificate equality")
    print(json.dumps({"status": report["status"], "rational_margins": len(margins),
                      "full_corner_aliases": 4*81, "near_aliases": 81,
                      "contact_deletion_detected": True,
                      "certificate": output.name}, sort_keys=True))


if __name__ == "__main__":
    main()
