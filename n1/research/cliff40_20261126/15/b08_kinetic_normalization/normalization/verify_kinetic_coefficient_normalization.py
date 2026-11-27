#!/usr/bin/env python3
"""Exact finite auxiliary checks; arbitrary-volume proof is in the companion note."""

import argparse
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


checks = []


def check(name, assertion, detail):
    if not bool(assertion):
        raise AssertionError(name)
    checks.append({"name": name, "passed": True, "detail": detail})


def zero(matrix):
    return all(sp.expand(entry) == 0 for entry in matrix)


def pfaffian_function(matrix):
    matrix = sp.ImmutableMatrix(matrix)

    @lru_cache(None)
    def evaluate(indices):
        if not indices:
            return sp.Integer(1)
        if len(indices) % 2:
            return sp.Integer(0)
        first = indices[0]
        return sp.expand(sum(
            (-1) ** (position + 1) * matrix[first, indices[position]]
            * evaluate(indices[1:position] + indices[position + 1:])
            for position in range(1, len(indices))
            if matrix[first, indices[position]] != 0
        ))

    return evaluate


def pfaffian(matrix):
    return pfaffian_function(matrix)(tuple(range(matrix.rows)))


def absolute_square(value):
    return sp.expand(value * sp.conjugate(value))


sigma_1 = sp.Matrix([[0, 1], [1, 0]])
sigma_2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sigma_3 = sp.diag(1, -1)
J = sp.Matrix([[0, 1], [-1, 0]])
gamma = [sp.kronecker_product(sigma_1, sigma_3),
         sp.kronecker_product(sigma_1, sigma_1),
         sp.kronecker_product(sigma_1, sigma_2),
         sp.kronecker_product(sigma_2, sp.eye(2))]
gamma_5_spin = sp.kronecker_product(sigma_3, sp.eye(2))
C_spin = sp.kronecker_product(sp.eye(2), J)
C = sp.kronecker_product(C_spin, sp.eye(3))
gamma_5 = sp.kronecker_product(gamma_5_spin, sp.eye(3))
color_pair = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])

check("complete Clifford and charge algebra",
      zero(C_spin.T + C_spin)
      and zero(C_spin.conjugate().T * C_spin - sp.eye(4))
      and all(zero(g.conjugate().T - g) for g in gamma)
      and all(zero(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                   - (2 if i == j else 0) * sp.eye(4))
              for i in range(4) for j in range(4))
      and all(zero(C_spin * g + g.T * C_spin) for g in gamma)
      and all(zero(g * gamma_5_spin + gamma_5_spin * g) for g in gamma)
      and zero(C_spin * gamma_5_spin - gamma_5_spin.T * C_spin),
      "All four spinors and all four Clifford generators are checked.")

r = sp.Symbol("r", positive=True)
z = sp.Symbol("z", real=True)
t = sp.Symbol("t", nonnegative=True)
mass = -r ** 2
K = sp.kronecker_product(sp.eye(4), sp.diag(1 + r ** 2, 0, 1 + r ** 2))
anti = r * (1 + r ** 2) * sp.kronecker_product(gamma[0], color_pair)
D = K + mass * sp.eye(12) + anti
H = sp.kronecker_product(sp.eye(4), sp.diag(1, -r ** 2, 1))
absolute_H = sp.kronecker_product(sp.eye(4), sp.diag(1, r ** 2, 1))
correction = absolute_H - H
interpolation = D + (1 + z) * correction / 2 + t * sp.eye(12)

check("full twelve-coordinate auxiliary structure",
      D.rows == 12 and zero((C * D).T + C * D)
      and zero(D.conjugate().T - gamma_5 * D * gamma_5)
      and zero(anti.conjugate().T + anti)
      and zero((D + D.conjugate().T) / 2 - H),
      "A complete auxiliary 4-spinor by 3-color algebra; no claim of compact Wilson realizability.")
check("full spin-independent positive kinetic form",
      zero(K - sp.kronecker_product(sp.eye(4), sp.diag(1 + r ** 2, 0, 1 + r ** 2)))
      and all(v >= 0 for v in K.diagonal()),
      "Every original spinor occurs with the same complete color kinetic matrix.")
check("complete absolute value and correction",
      zero(absolute_H ** 2 - H ** 2)
      and all(v >= 0 for v in absolute_H.diagonal())
      and correction.trace() == 8 * r ** 2 and correction.rank() == 4,
      "The exact reflection correction has trace 8 r² and rank four.")
check("exact interpolation endpoints",
      zero(interpolation.subs({z: -1, t: 0}) - D)
      and zero(interpolation.subs({z: 1, t: 0}) - D - correction),
      "The original vacuum and complete kinetic majorant are the actual endpoints.")

polynomial = sp.expand(pfaffian(C * interpolation) / pfaffian(C))
expected = (1 + t) ** 2 * ((1 + t) * (t + r ** 2 * z)
                         + r ** 2 * (1 + r ** 2) ** 2) ** 2
check("complete Pfaffian polynomial identity",
      sp.expand(polynomial - expected) == 0,
      "Direct 12-coordinate Pfaffian recursion proves the entire z,t polynomial.")
check("every mixed kinetic and source coefficient",
      all(value >= 0 for value in sp.Poly(polynomial, z, t, r).coeffs())
      and sp.degree(polynomial, z) == 2 and sp.degree(polynomial, t) == 6,
      "All mixed coefficients are exact nonnegative integer polynomials in the positive r.")
vacuum_polynomial = polynomial.subs(t, 0)
even = sp.expand(sum(vacuum_polynomial.coeff(z, j) for j in range(0, 3, 2)))
odd = sp.expand(vacuum_polynomial.coeff(z, 1))
physical = sp.expand(polynomial.subs({z: -1, t: 0}))
majorant = sp.expand(polynomial.subs({z: 1, t: 0}))
check("exact parity identity with original denominator",
      sp.expand(physical - (even - odd)) == 0
      and sp.expand(majorant - (even + odd)) == 0
      and sp.cancel(majorant / physical - 1 - 2 * odd / physical) == 0,
      "The original signed vacuum is the even sum minus the odd sum.")
check("strictly positive small original vacuum",
      sp.expand(physical - r ** 8 * (2 + r ** 2) ** 2) == 0
      and sp.expand(majorant - r ** 4 * (2 + 2 * r ** 2 + r ** 4) ** 2) == 0,
      "The reflection excess persists even when the original auxiliary vacuum is positive.")
check("trace-small normalization divergence",
      sp.cancel(majorant / physical - r ** (-4)
                - (r ** 2 + 1) * (r ** 4 + 3 * r ** 2 + 4)
                / (r ** 2 * (r ** 2 + 2) ** 2)) == 0,
      "Exact nonnegative factorization proves majorant/physical >= r^(-4).")
check("exact parity imbalance gap",
      sp.cancel(odd / even - 2 * (1 + r ** 2) ** 2
                / ((1 + r ** 2) ** 4 + 1)) == 0
      and sp.cancel(1 - odd / even - r ** 4 * (2 + r ** 2) ** 2
                    / ((1 + r ** 2) ** 4 + 1)) == 0,
      "The odd/even ratio tends to one while trace and rank budgets remain small.")

source_color = sp.Matrix([[1, 1, 0], [0, 1, 0], [0, 0, 1]])
F = sp.kronecker_product(sp.eye(4), source_color)
R = F.conjugate().T * F
noncommuting = D + (1 + z) * correction / 2 + t * R
noncommuting_polynomial = sp.expand(pfaffian(C * noncommuting) / pfaffian(C))
check("complete noncommuting compatible source rows",
      zero(F.conjugate() * C - C * F)
      and zero(F * gamma_5 - gamma_5 * F)
      and not zero(R * K - K * R),
      "All twelve source rows remain; their Gram does not commute with the kinetic form.")
check("all noncommuting mixed coefficients",
      all(value >= 0 for value in sp.Poly(noncommuting_polynomial, z, t, r).coeffs())
      and sp.expand(noncommuting_polynomial
                    - (1 + t) ** 2 * (r ** 2 * (1 + r ** 2) ** 2
                    + r ** 2 * z * (1 + t) + 2 * t + t ** 2) ** 2) == 0,
      "A second entire 12-coordinate polynomial has nonnegative coefficients without commutation.")

r_value = sp.Rational(1, 64)
t_value = sp.Rational(1, 17)
D_value = D.subs(r, r_value)
evaluate = pfaffian_function(C * D_value)
complete_coefficients = {}
for degree in range(13):
    for subset in combinations(range(12), degree):
        if degree % 2:
            complete_coefficients[subset] = sp.Integer(0)
        else:
            complement = tuple(i for i in range(12) if i not in subset)
            inversions = sum(i - position for position, i in enumerate(subset))
            complete_coefficients[subset] = (
                (-1) ** inversions * evaluate(complement) / pfaffian(C)
            )
norm_squared = sum(t_value ** len(subset) * absolute_square(value)
                   for subset, value in complete_coefficients.items())
imaginary_probe = pfaffian(C * (D_value + sp.I * t_value * gamma_5)) / pfaffian(C)
real_probe = polynomial.subs({r: r_value, z: 1, t: t_value})
check("complete 4096-subset source enumeration",
      len(complete_coefficients) == 4096
      and all(value == 0 for subset, value in complete_coefficients.items()
              if len(subset) % 2)
      and complete_coefficients[()] == physical.subs(r, r_value)
      and complete_coefficients[tuple(range(12))] != 0,
      "Every original subset is included, with vacuum, parity zeros, contacts and saturation.")
check("exact imaginary chirality norm identity",
      sp.expand(norm_squared - absolute_square(imaginary_probe)) == 0,
      "The entire source norm is computed independently from complementary Pfaffian minors.")
check("complete original-normalized source majorant",
      real_probe > 0 and real_probe ** 2 >= norm_squared
      and physical.subs(r, r_value) > 0,
      "The whole source norm is compared while retaining the original positive auxiliary vacuum denominator.")
check("negative fixture lies in original signed cap",
      -sp.Rational(1, 2592) <= -r_value ** 2 < 0,
      "This is only an auxiliary matrix in the cap, not a Wilson gauge background.")

weights = [sp.Rational(1, 7), sp.Rational(2, 7), sp.Rational(4, 7)]
mixture = sp.Integer(0)
mixture_physical = sp.Integer(0)
for parameter, weight in zip(range(3), weights):
    fixture_anti = r_value * (1 + parameter * r_value ** 2) * sp.kronecker_product(gamma[0], color_pair)
    fixture_D = H.subs(r, r_value) + fixture_anti
    fixture_poly = sp.expand(pfaffian(C * (
        fixture_D + (1 + z) * correction.subs(r, r_value) / 2
    )) / pfaffian(C))
    check("positive coefficient fixture " + str(parameter),
          all(value >= 0 for value in sp.Poly(fixture_poly, z).coeffs()),
          "A fixed-mass full twelve-coordinate auxiliary integral specimen.")
    if parameter == 0:
        check("entire original kernel fixture retained",
              fixture_D.det() == 0 and fixture_D.rank() == 8
              and fixture_poly.subs(z, -1) == 0 and fixture_poly.subs(z, 1) > 0,
              "Four original kernel coordinates remain in the full matrix; reflection coefficients are still defined.")
    mixture += weight * fixture_poly
    mixture_physical += weight * fixture_poly.subs(z, -1)
mixture = sp.expand(mixture)
mixture_even = sum(mixture.coeff(z, j) for j in range(0, 3, 2))
mixture_odd = mixture.coeff(z, 1)
check("independent positive weighted integral parity identity",
      sum(weights) == 1 and mixture_physical > 0
      and mixture_physical == mixture_even - mixture_odd
      and sp.cancel(mixture.subs(z, 1) / mixture_physical
                    - (mixture_even + mixture_odd) / (mixture_even - mixture_odd)) == 0,
      "Finite positive integration preserves the exact original-denominator even/odd formula.")
check("bounded-cost four criterion",
      sp.expand(4 * (mixture_even - mixture_odd)
                - (mixture_even + mixture_odd)
                - (3 * mixture_even - 5 * mixture_odd)) == 0,
      "The inequality threshold is exactly odd <= (3/5) even.")

negative_control = z ** 2 - z + 1
check("positive-values-only inference negative control",
      sp.expand(negative_control - ((z - sp.Rational(1, 2)) ** 2
                                   + sp.Rational(3, 4))) == 0
      and negative_control.coeff(z, 1) == -1
      and sp.re((1 + sp.sqrt(3) * sp.I) / 2) == sp.Rational(1, 2),
      "Positive real-axis values alone do not give coefficient positivity; this polynomial has a right-half-plane root.")

parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
certificate = {
    "author": "ChatGPT, GPT-6 Astra Pro, /root/normalization_research",
    "human_operator": "Li Botao",
    "input_commit": "2ff35ee69e7c133c65a9efdfd465145e667ff2aa",
    "scope": "Exact finite auxiliary full-matrix and entire-source algebra. No assertion of compact Wilson realization, arbitrary-volume certification, or milestone closure.",
    "development_record": "The initial author replay exposed a transcription error in the verifier's expected factor for the ratio minus r^(-4). The exact symbolic difference corrected it to (r^2+1)(r^4+3r^2+4)/(r^2(r^2+2)^2). The analytic inequality and matrix fixture were unchanged; only the completed replay is certified.",
    "declared_grouped_checks": len(checks),
    "all_passed": all(item["passed"] for item in checks),
    "complete_source_subsets": len(complete_coefficients),
    "source_nonzero_coefficients": sum(value != 0 for value in complete_coefficients.values()),
    "fixture": {
        "mass": str(-r_value ** 2),
        "source_probe": str(t_value),
        "physical_vacuum": str(physical.subs(r, r_value)),
        "reflected_vacuum": str(majorant.subs(r, r_value)),
        "kinetic_trace": str((8 * r ** 2).subs(r, r_value)),
        "vacuum_comparison_ratio": str((majorant / physical).subs(r, r_value)),
        "complete_source_norm_squared": str(norm_squared),
        "complete_source_majorant": str(real_probe),
        "saturation_coefficient": str(complete_coefficients[tuple(range(12))]),
        "positive_mixture_physical_vacuum": str(mixture_physical),
        "positive_mixture_comparison_ratio": str(mixture.subs(z, 1) / mixture_physical),
    },
    "sha256": {
        name: hashlib.sha256((here / name).read_bytes()).hexdigest()
        for name in ["complete_kinetic_coefficient_normalization.md",
                     "verify_kinetic_coefficient_normalization.py"]
    },
    "checks": checks,
}
serialized = json.dumps(certificate, indent=2, ensure_ascii=False) + "\n"
if args.output:
    args.output.write_text(serialized)
print(json.dumps({"declared_grouped_checks": len(checks),
                  "all_passed": True,
                  "complete_source_subsets": len(complete_coefficients),
                  "proof_sha256": certificate["sha256"]["complete_kinetic_coefficient_normalization.md"]}))
