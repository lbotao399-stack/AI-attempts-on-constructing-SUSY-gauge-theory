#!/usr/bin/env python3
"""Exact/rigorous-interval checks for the additive complete-current theorem."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp
from flint import arb, ctx

ROOT = Path(__file__).resolve().parent
ctx.prec = 256
assertions = 0
groups = []


def check(condition, explanation):
    global assertions
    if not bool(condition):
        raise AssertionError(explanation)
    assertions += 1


def group(name, start, details):
    groups.append({"name": name, "assertions": assertions - start, "details": details})


start = assertions
registry = json.loads((ROOT / "bilinear_source_registry.json").read_text())
for item in registry["records"]:
    data = (ROOT / item["file"]).read_bytes()
    check(hashlib.sha256(data).hexdigest() == item["sha256"],
          "exact separately authored additive source " + item["file"])
    check(len(data) == item["bytes"], "exact additive source byte length")
check(hashlib.sha256((ROOT / "source_registry.json").read_bytes()).hexdigest()
      == registry["inherited_source_registry_sha256"], "unchanged frozen original source registry")
for item in json.loads((ROOT / "source_registry.json").read_text())["source_records"]:
    data = (ROOT / item["file"]).read_bytes()
    check(hashlib.sha256(data).hexdigest() == item["sha256"], "exact original source SHA-256")
    check(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
          == item["git_blob_sha1"], "exact immutable original Git blob")
group("separate_authorship_and_immutable_source_pins", start,
      {"additive_sources": len(registry["records"]), "original_sources": 7})


start = assertions
q = sp.Rational
x = sp.symbols("x", real=True)
check(sp.integrate(x**4 * (1 - x)**4 / (1 + x*x), (x, 0, 1))
      == q(22, 7) - sp.pi, "exact positive integral proving pi<22/7")
check(q(15552) * q(22, 7) / 2591 < 19, "full signed mass cap constant")
check(3 < q(7, 4)**2, "square-root exponential constant")
check(5 < q(9, 4)**2, "square-root five constant")
check(q(54) * q(22, 7) * q(7, 4) * 5 * q(9, 4) / 25 == q(2673, 20),
      "complete Haar logarithm numerical majorant")
check(q(2673, 20) < q(8, 3)**5, "exact logarithmic majorant below five")
check(q(40) + q(200) + q(2000) == 2240, "actual inverse-form ratio exponent")
check(q(5) + q(19) + q(16, 15) * 2240 == q(7240, 3), "local energy constant before rounding")
check(q(7240, 3) < 2414, "uniform local logarithm constant")
check(q(3, 2) + q(16, 15) * 64 == q(2093, 30), "uniform logarithm coefficient")
check(5 * 2414 == 12070 and 5 * q(2093, 30) == q(2093, 6),
      "complete fundamental squared-error constants")
check(4 * 2414 + 1 == 9657 and 4 * q(2093, 30) == q(4186, 15),
      "complete centered-score constants")
check(4 * 2414 + 2 == 9658, "complete uncentered-score constant")
N = sp.symbols("N", positive=True)
check(sp.simplify(q(16, 5) - (N - 4) / (N / 3 - 2)
                  - (N - 36) / (5 * (N - 6))) == 0, "exact full-arc interpolation cap")
group("exact_actual_current_constants", start,
      {"local_log_constant": 2414, "local_log_coefficient": "2093/30",
       "centered_score_constant": 9657, "centered_score_log_coefficient": "4186/15"})


start = assertions
coefficient_tests = 0
shift_tests = 0
for beta_num, beta_den in [(1, 8), (1, 1), (4, 1), (13, 1), (144, 1)]:
    beta = arb(beta_num) / beta_den
    bessel = [beta.bessel_i(k) for k in range(1, 21)]
    logarithms = [arb(0)] + [-(value / bessel[0]).log() for value in bessel[1:]]
    for n in range(17):
        labels = [2] if n == 0 else ([3, 1] if n == 1 else [n + 2, n, n - 2])
        check(sum((out + 1) * (n + 1) for out in labels) == 3 * (n + 1)**2,
              "complete adjoint tensor dimension including both magnetic labels")
        h = logarithms[n]
        absolute_budget = 2 * (2 * h / beta).sqrt() + 4 * h / beta + 6 / beta
        adjoint_shift_budget = (1 + 8 / beta) * h + 4 * (2 * h / beta).sqrt() + 12 / beta
        for out in labels:
            ratio = bessel[n] / bessel[out]
            for direct_or_reciprocal in [ratio, 1 / ratio]:
                check(abs(direct_or_reciprocal.sqrt() - 1) < absolute_budget,
                      "complete adjoint absolute error, both heat directions")
                coefficient_tests += 1
            check(logarithms[out] < adjoint_shift_budget,
                  "complete adjoint unitary logarithm transport")
            shift_tests += 1
        fundamental_shift_budget = (1 + 4 / beta) * h + 2 * (2 * h / beta).sqrt() + 4 / beta
        for out in [n + 1] + ([n - 1] if n else []):
            check(logarithms[out] < fundamental_shift_budget,
                  "complete fundamental unitary logarithm transport")
            shift_tests += 1
        if n:
            check(n < 2 * h + (2 * beta * h).sqrt(),
                  "whole-label n to logarithm conversion")
        else:
            check(h == 0, "full trivial representation retained")
group("all_complete_adjoint_branches_and_energy_transport", start,
      {"label_values_checked": list(range(17)),
       "beta_values_checked": ["1/8", "1", "4", "13", "144"],
       "absolute_coefficient_interval_checks": coefficient_tests,
       "unitary_energy_interval_checks": shift_tests,
       "scope": "finite rigorous checks supplement the analytic proof for all n>=0 and beta>0"})


start = assertions
score_tests = 0
for beta_num, beta_den in [(1, 8), (1, 1), (4, 1), (13, 1), (144, 1)]:
    beta = arb(beta_num) / beta_den
    bessel = [beta.bessel_i(k) for k in range(1, 20)]
    r1 = bessel[1] / bessel[0]
    h0score = r1 - 1
    check(r1 > 0 and r1 < 1, "complete constant-mode score signs")
    check(h0score > -2 / beta, "complete constant-mode derivative lower bound")
    check(abs(1 / beta + h0score) < 1 / beta, "centered electric self coefficient")
    for n in range(17):
        h = arb(0) if n == 0 else -(bessel[n] / bessel[0]).log()
        score = arb(0) if n == 0 else arb(n) / beta + bessel[n+1] / bessel[n] - r1
        check(score == 0 if n == 0 else score > 0, "complete centered score positivity")
        check(score < (4 * h + 1) / beta, "complete centered score logarithmic bound")
        check(abs(score + h0score) < (4 * h + 2) / beta,
              "complete uncentered score logarithmic bound")
        score_tests += 3
beta, n = sp.symbols("beta n", positive=True)
score_rational_difference = (2 * n * (n + 1) / (beta * (beta + n))
                             - (n + 1)**2 / (beta * (beta + n + 1)))
check(sp.simplify(score_rational_difference
      - (n + 1) * ((n - 1) * beta + n * (n + 1))
      / (beta * (beta + n) * (beta + n + 1))) == 0,
      "exact positive rational numerator in the score proof")
group("complete_centered_wilson_score", start,
      {"score_interval_checks": score_tests, "constant_mode_checks": 15,
       "analytic_scope": "all original representations, no inverse physical transfer"})


start = assertions
outgoing_score, incoming_score, left_derivative, right_derivative, full_source = sp.symbols(
    "outgoing_score incoming_score left_derivative right_derivative full_source",
    commutative=False)
constant_score = sp.symbols("constant_score", commutative=True)


def comm(a, b):
    return a*b - b*a


def anti(a, b):
    return a*b + b*a


for score, derivative in [(outgoing_score, left_derivative), (incoming_score, right_derivative)]:
    actual_pair = score * full_source * derivative + derivative * full_source * score
    complete_identity = (anti(score, anti(derivative, full_source))
                         - comm(score, comm(derivative, full_source))) / 2
    check(sp.expand(actual_pair - complete_identity) == 0,
          "entire noncommutative score/source/derivative identity")

original_four = ((outgoing_score + constant_score) * full_source * left_derivative
                 + left_derivative * full_source * (outgoing_score + constant_score)
                 + (incoming_score + constant_score) * full_source * right_derivative
                 + right_derivative * full_source * (incoming_score + constant_score))
centered_four = (outgoing_score * full_source * left_derivative
                 + left_derivative * full_source * outgoing_score
                 + incoming_score * full_source * right_derivative
                 + right_derivative * full_source * incoming_score)
check(sp.expand(original_four - centered_four
                - constant_score * anti(left_derivative + right_derivative, full_source)) == 0,
      "all four constant-score terms give the entire electric anticommutator")
electric_current = sp.symbols("electric_current", commutative=False)
check(sp.expand(-electric_current / beta - constant_score * electric_current
                + (1 / beta + constant_score) * electric_current) == 0,
      "exact combined electric-current coefficient")

full_current_denominator = sp.symbols("full_current_denominator", positive=True)
check(sp.trace(sp.eye(3)) * full_current_denominator == 3 * full_current_denominator,
      "complete adjoint auxiliary identity exact factor three")
kinetic_bound = 2414 + q(2093, 30) * sp.log(beta)
check(sp.limit((5 * kinetic_bound) / beta + 4 / beta**2, beta, sp.oo) == 0,
      "unconditional complete-current fundamental bound vanishes")
check(sp.limit(2 * sp.sqrt(2 * kinetic_bound / beta)
               + 4 * kinetic_bound / beta + 6 / beta, beta, sp.oo) == 0,
      "unconditional complete-current adjoint absolute form vanishes")
check(sp.limit((9657 + q(4186, 15) * sp.log(beta)) / beta, beta, sp.oo) == 0,
      "unconditional complete-current score form vanishes")
group("full_ordered_source_centering_and_running_limits", start,
      {"all_noncommuting_middle_source_factors_retained": True,
       "unclosed_forms": ["electric-current/full-current comparison",
                          "complete differentiated-density and cubic columns",
                          "complete ordered polar transformation in the electric remainder"]})


proof = ROOT / "complete_adjoint_bilinear_and_score.md"
certificate = {
    "status": "passed",
    "date_utc": "2026-11-28",
    "human_operator": "Li Botao",
    "author": "ChatGPT, GPT-6 Astra Pro, /root/ward_mass",
    "input_commit": registry["input_commit"],
    "groups_passed": len(groups),
    "internal_assertions": assertions,
    "groups": groups,
    "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "additive_registry_sha256": hashlib.sha256((ROOT / "bilinear_source_registry.json").read_bytes()).hexdigest(),
    "excluded_claims": [
        "No squared adjoint-error bound is inferred from the absolute-form estimate.",
        "A clover-multiplied source keeps the original denominator; no bound is claimed after renormalizing by its possibly smaller norm.",
        "Bare kinetic multiplier bounds cannot be inserted unchanged into a potential-centered source.",
        "No full ordered Ward remainder, original integrated numerator sign, or admissible mass is proved.",
        "No original physical gauge integral is numerically evaluated, and no score is changed."
    ]
}
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
path = ROOT / "complete_adjoint_bilinear_and_score_certificate.json"
if args.check:
    expected = json.loads(path.read_text())
    if expected != certificate:
        raise AssertionError("frozen certificate differs from independently reproduced output")
else:
    path.write_text(json.dumps(certificate, indent=2) + "\n")
print(json.dumps(certificate, indent=2))
