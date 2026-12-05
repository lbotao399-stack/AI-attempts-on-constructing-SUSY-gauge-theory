#!/usr/bin/env python3
"""Exact finite controls for real compact overlap integration/extraction.

These controls do not certify polymer convergence, real-jet bounds, scale
admission, reflection positivity, or a scientific score.  They verify actual
donor transpose classes, all original clover probe rows, and complete even
source/event-tag bookkeeping including a nonquadratic coefficient.
"""

import argparse
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import sympy as sp

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
CHECKS = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append(name)


def donor_controls():
    path = ROOT / "n1/research/overlap_adjoint_20261205/verify_overlap.py"
    spec = importlib.util.spec_from_file_location("literal_overlap_donor", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    gamma, chir, spinj = module.spin_matrices()
    c = spinj.inv() * chir
    basis = []
    mass, deriv = [], []
    for n in range(5):
        for labels in itertools.combinations(range(4), n):
            v = sp.eye(4)
            for i in labels:
                v = v * gamma[i]
            check(f"transpose_{labels}", v.T * c == (-1) ** (n * (n + 1) // 2) * c * v)
            is_skew = (c * v).T == -(c * v)
            check(f"mass_class_{labels}", is_skew == (n in (0, 3, 4)))
            (mass if is_skew else deriv).append(labels)
            basis.append((labels, v))
    check("six_full_mass_channels", len(mass) == 6)
    check("ten_full_derivative_matrices", len(deriv) == 10)
    check("full_sixty_eight_channels", 1 + len(mass) + 4 * len(deriv) + 21 == 68)
    for i, (li, vi) in enumerate(basis):
        for j, (lj, vj) in enumerate(basis):
            check(f"full_spin_color_gram_{i}_{j}", 3 * sp.trace(vi.H * vj) == 12 * int(i == j))
    return {"mass_labels_zero_based": mass, "derivative_labels_zero_based": deriv,
            "all_spin_color_trace_normalization": 12}


def add_sparse(d, key, value):
    d[key] = d.get(key, 0) + value
    if not d[key]:
        del d[key]


def shift(x, axis, step, period):
    y = list(x)
    y[axis] = (y[axis] + step) % period
    return tuple(y)


def sparse_actual_clover(pattern, period):
    """Sparse oriented plaquettes and their four actual clover leaves."""
    planes = list(itertools.combinations(range(4), 2))
    linear, cubic = [], []
    for mu, nu in planes:
        flux = {}
        for x, axis, coefficient in pattern:
            x = tuple(x)
            if axis == mu:
                add_sparse(flux, x, coefficient)
                add_sparse(flux, shift(x, nu, -1, period), -coefficient)
            elif axis == nu:
                add_sparse(flux, shift(x, mu, -1, period), coefficient)
                add_sparse(flux, x, -coefficient)
        l, m = {}, {}
        for x, value in flux.items():
            anchors = (x, shift(x, mu, 1, period), shift(x, nu, 1, period),
                       shift(shift(x, mu, 1, period), nu, 1, period))
            for y in anchors:
                add_sparse(l, y, value)
                add_sparse(m, y, value ** 3)
        linear.append(l)
        cubic.append(m)
    channels = list(itertools.combinations_with_replacement(range(6), 2))
    quadratic, fourth = [], []
    for p, q in channels:
        quadratic.append(sum(v * linear[q].get(x, 0) for x, v in linear[p].items()))
        fourth.append(sum(v * cubic[q].get(x, 0) for x, v in linear[p].items())
                      + sum(v * linear[q].get(x, 0) for x, v in cubic[p].items()))
    return quadratic, fourth


def gauge_controls():
    path = ROOT / "n1/research/stage40_connected_20261124/extraction/finite_cutoff_gauge_probes_certificate.json"
    cert = json.loads(path.read_text())
    rows = []
    for i, probe in enumerate(cert["probes"]):
        quadratic, fourth = sparse_actual_clover(probe["links"], cert["period"])
        row = quadratic if probe["degree"] == 2 else fourth
        check(f"actual_sparse_clover_probe_{i}", row == cert["integer_response_matrix"][i])
        rows.append(row)
    matrix = sp.Matrix(rows)
    response = sp.diag(*[sp.Rational(v) for v in cert["response_row_scales"]]) * matrix
    inverse = sp.Matrix([[sp.Rational(v) for v in row] for row in cert["inverse_response_matrix"]])
    check("actual_gauge_inverse_left", inverse * response == sp.eye(21))
    check("actual_gauge_inverse_right", response * inverse == sp.eye(21))
    check("actual_gauge_integer_determinant", matrix.det() == int(cert["integer_response_determinant"]))
    null = sp.Matrix(cert["quadratic_null_vector"])
    check("all_twenty_quadratic_rows_annihilate_theta", sp.Matrix(rows[:20]) * null == sp.zeros(20, 1))
    check("fourth_theta_channel_retained", (response * null)[20] == -sp.Rational(13, 128))
    sums = [sum(abs(inverse[i, j]) for i in range(21)) for j in range(21)]
    check("quadratic_probe_inverse_bound", sum(sums[:20]) < 462)
    check("fourth_probe_inverse_bound", sums[20] == sp.Rational(384, 13) < 30)
    return {"source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "integer_determinant": str(matrix.det()), "theta_fourth_response": "-13/128",
            "quadratic_inverse_sum": str(sum(sums[:20])), "fourth_inverse_sum": str(sums[20])}


# A complete exterior algebra times two commuting square-zero event tags.
# Keys are (physical exterior mask, even event mask); physical generators 4,5
# are external odd source coordinates.  No physical degree is truncated.
def clean(poly):
    return {key: sp.cancel(value) for key, value in poly.items() if value != 0}


def plus(*polys):
    out = {}
    for p in polys:
        for key, value in p.items():
            out[key] = out.get(key, 0) + value
    return clean(out)


def scale(poly, number):
    return clean({key: value * number for key, value in poly.items()})


def times(left, right):
    out = {}
    for (a, ta), va in left.items():
        for (b, tb), vb in right.items():
            if a & b or ta & tb:
                continue
            crossings = sum((b & ((1 << i) - 1)).bit_count() for i in range(6) if a & (1 << i))
            key = (a | b, ta | tb)
            out[key] = out.get(key, 0) + (-1) ** crossings * va * vb
    return clean(out)


ONE = {(0, 0): sp.Integer(1)}


def exponential(poly):
    check("exponential_has_zero_scalar", poly.get((0, 0), 0) == 0)
    out, term = dict(ONE), dict(ONE)
    for n in range(1, 10):
        term = scale(times(term, poly), sp.Rational(1, n))
        out = plus(out, term)
        if not term:
            return out
    raise AssertionError("Unexpected nilpotence degree")


def logarithm(poly):
    check("logarithm_has_unit_scalar", poly.get((0, 0), 0) == 1)
    x = plus(poly, scale(ONE, -1))
    out, power = {}, dict(ONE)
    for n in range(1, 10):
        power = times(power, x)
        out = plus(out, scale(power, sp.Rational((-1) ** (n + 1), n)))
        if not power:
            return out
    raise AssertionError("Unexpected nilpotence degree")


def tagged_controls():
    full = {}
    direct = {0: {}, 1: {}, 2: {}, 3: {}}
    for serial, (rare0, rare1) in enumerate(itertools.product((0, 1), repeat=2), 1):
        weight = sp.Rational(serial, 10)
        physical = {}
        for i, j in itertools.combinations(range(6), 2):
            physical[((1 << i) | (1 << j), 0)] = sp.Rational(serial + i - 2 * j, 11)
        # A genuine even nonquadratic input coefficient, retained exactly.
        physical[(15, 0)] = sp.Rational(2 * serial - 3, 7)
        density = exponential(physical)
        event = dict(ONE)
        if rare0:
            event = times(event, {(0, 0): 1, (0, 1): 1})
        if rare1:
            event = times(event, {(0, 0): 1, (0, 2): 1})
        full = plus(full, scale(times(density, event), weight))
        for mask in direct:
            if (not mask & 1 or rare0) and (not mask & 2 or rare1):
                direct[mask] = plus(direct[mask], scale(density, weight))
    reconstructed = exponential(logarithm(full))
    for ext in range(64):
        for tag in range(4):
            check(f"complete_log_exp_slot_{ext}_{tag}",
                  reconstructed.get((ext, tag), 0) == full.get((ext, tag), 0))
            check(f"complete_event_source_slot_{ext}_{tag}",
                  full.get((ext, tag), 0) == direct[tag].get((ext, 0), 0))
    check("saturated_physical_source_retained", full.get((63, 3), 0) != 0)
    return {"complete_coefficient_slots": 256, "comparisons": 512,
            "saturated_physical_and_both_event_coefficient": str(full[(63, 3)]),
            "scope": "Finite algebra fixture, not a physical overlap measure or Gaussian-tail computation."}


def scalar_controls():
    # Field counting and the exact Wilson constant in the original gauge weight.
    check("hard_fiber_320_before_forest", 4 * 81 - 4 == 320)
    check("hard_fiber_240_after_forest", 320 - (81 - 1) == 240)
    check("real_coordinate_count_720", 3 * 240 == 720)
    check("fine_plaquette_count_486", 6 * 81 == 486)
    beta, trace = sp.symbols("beta trace", real=True)
    check("original_Wilson_constant", sp.expand(beta - beta * 2 * (2 - trace) / 4 - beta * trace / 2) == 0)
    check("Gaussian_precision_shares", sp.Rational(1, 4) + sp.Rational(1, 8) + sp.Rational(1, 8) == sp.Rational(1, 2))
    check("marked_budget_strict", sp.Rational(1, 8) + sp.Rational(1, 16) < sp.Rational(1, 4))
    check("canonical_C10_radius_two_contraction", sp.Rational(2, 9) + sp.Rational(3, 4) == sp.Rational(35, 36) < 2)
    check("projective_C10_radius_two_contraction", sp.Rational(6, 5) + sp.Rational(3, 4) == sp.Rational(39, 20) < 2)
    # The ordinary event logarithm must retain repeated powers; squarefree
    # controls above cover distinct physical event coefficients only.
    t = sp.Symbol("ordinary_event_tag")
    probability = sp.Rational(2, 5)
    ordinary_log = sp.series(sp.log(1 + probability * t), t, 0, 11).removeO()
    for n in range(1, 11):
        check(f"ordinary_event_repeated_log_power_{n}",
              ordinary_log.coeff(t, n) == (-1) ** (n + 1) * probability ** n / n)
    check("ordinary_event_log_second_power_is_retained", ordinary_log.coeff(t, 2) == -sp.Rational(2, 25))
    return {"free_links_per_cell": 240, "real_coordinates_per_cell": 720,
            "plaquettes_per_cell": 486, "good_ball_factors_per_cell": 240,
            "ordinary_event_log_checked_orders": 10}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE / "exact_controls_receipt.json")
    args = parser.parse_args()
    results = {"donor": donor_controls(), "clover": gauge_controls(),
               "tagged_exterior": tagged_controls(), "scalar_factors": scalar_controls()}
    result = {"author": "GPT-6 Astra Pro /root/overlap_audit", "human_operator": "Li Botao",
              "assessment_input": "6035fea1e48b7fbf4cd5d66beff61fda9101ecba",
              "supplier_input": "1d383577891aae0fb515c86c5817da9657528b94",
              "exact_assertions": len(CHECKS), "checks": CHECKS, "results": results,
              "scientific_scope": "Exact finite algebra and original local clover probes only; no analytic gate is certified."}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"exact_assertions": len(CHECKS), "receipt": str(args.output),
                      "saturated_event_coefficient": results["tagged_exterior"]["saturated_physical_and_both_event_coefficient"]}))


if __name__ == "__main__":
    main()
