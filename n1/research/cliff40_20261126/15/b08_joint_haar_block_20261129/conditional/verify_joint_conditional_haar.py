#!/usr/bin/env python3
"""Exact finite audits of the new joint conditional identities.

These checks do not evaluate the interacting N=36 integral or prove a
current-relative estimate.  All matrix and Grassmann calculations use
exact rational/symbolic arithmetic.  The N=36 check is combinatorial.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
IDENTITY = HERE / "joint_conditional_haar_identity.md"
RECEIPT = HERE / "joint_conditional_haar_checks.json"
I2 = sp.eye(2)
ZERO2 = sp.zeros(2)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.Matrix([[1, 0], [0, -1]]),
)
GENERATORS = tuple(-sp.I * p / 2 for p in PAULI)


def exact_zero(value):
    if isinstance(value, sp.MatrixBase):
        assert all(sp.expand(v) == 0 for v in value), value
    else:
        assert sp.expand(value) == 0, value


def su2(axis, numerator=3, denominator=5):
    # Only the exact 3-4-5 and 5-12-13 choices below are used.
    off = {5: 4, 13: 12}[denominator]
    return (numerator * I2 + off * sp.I * PAULI[axis]) / denominator


def shift(site, direction, amount, n):
    step = n**direction
    coordinate = (site // step) % n
    return site + (((coordinate + amount) % n) - coordinate) * step


def original_path(steps, start, n):
    """Return each original positive bond, sign, and final vertex."""
    site = start
    bonds = []
    for direction, sign in steps:
        if sign < 0:
            site = shift(site, direction, -1, n)
        bonds.append((4 * site + direction, sign))
        if sign > 0:
            site = shift(site, direction, 1, n)
    return bonds, site


def clover(mu, nu):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def geometry_group():
    n = 36
    t = n // 3
    block = set()
    for time in (0, t):
        for spatial in range(n**3):
            site = time + n * spatial
            block.update(4 * site + direction for direction in (1, 2, 3))
            block.add(4 * site)
            block.add(4 * shift(site, 0, -1, n))
    block.update(4 * time for time in range(n))
    assert len(block) == 10 * n**3 + n - 4 == 466592

    pair_index = {pair: index for index, pair in enumerate(itertools.combinations(range(4), 2))}
    touching = set()
    for bond in block:
        site, direction = divmod(bond, 4)
        for other in range(4):
            if other == direction:
                continue
            pair = pair_index[tuple(sorted((direction, other)))]
            touching.add(6 * site + pair)
            touching.add(6 * shift(site, other, -1, n) + pair)
    assert len(touching) == 18 * n**3 + 6 * n - 24 == 840000
    assert all(4 * time in block for time in range(n))

    whole_support = set()
    opposite_support = set()
    central_link_counts = {"long": set(), "electric": set(), "magnetic": set()}
    checked = 0
    for direction in (1, 2, 3):
        words = (
            ((0, 1), (direction, 1), (0, -1), (0, -1), (direction, -1), (0, 1)),
            ((0, -1), (direction, -1), (0, 1), (0, 1), (direction, 1), (0, -1)),
        )
        for word in words:
            bonds, final = original_path(word, t, n)
            assert final == t and len({bond for bond, _ in bonds}) == 6
            whole_support.update(bond for bond, _ in bonds)
            central_link_counts["long"].add(sum((bond // 4) % n == t and bond % 4 != 0 for bond, _ in bonds))
            checked += 1
    for mu, nu in itertools.combinations(range(4), 2):
        for word in clover(mu, nu):
            for time, support in ((t, whole_support), (0, opposite_support)):
                bonds, final = original_path(word, time, n)
                assert final == time and len({bond for bond, _ in bonds}) == 4
                support.update(bond for bond, _ in bonds)
                checked += 1
                if time == t:
                    kind = "electric" if mu == 0 else "magnetic"
                    central_link_counts[kind].add(sum((bond // 4) % n == t and bond % 4 != 0 for bond, _ in bonds))
    assert whole_support.isdisjoint(opposite_support)
    assert {(bond // 4) % n for bond in whole_support}.isdisjoint(
        {(bond // 4) % n for bond in opposite_support}
    )
    assert central_link_counts == {"long": {0}, "electric": {1}, "magnetic": {4}}
    return {
        "name": "original_N36_block_and_both_source_path_supports",
        "passed": True,
        "block_links": len(block),
        "touching_plaquettes": len(touching),
        "arc_lengths": [t, n - t],
        "closed_ordered_paths_checked": checked,
        "central_spatial_occurrences_per_path": {key: list(value) for key, value in central_link_counts.items()},
        "scope": "Exact original lattice geometry only; no gauge or fermion integral evaluated.",
    }


def gauge_centering_group():
    g, h = su2(0), su2(2, 5, 13)
    past_x, past_y = su2(1), su2(0, 5, 13)
    next_x, next_y = su2(2), su2(1, 5, 13)
    previous, central, following = su2(0), su2(1), su2(2)
    u = past_x.inv() * previous * past_y
    v = next_x * following * next_y.inv()
    up = (past_x * g.inv()).inv() * previous * (past_y * h.inv())
    vp = (g * next_x) * following * (h * next_y).inv()
    wp = g * central * h.inv()
    exact_zero(up - g * u * h.inv())
    exact_zero(vp - g * v * h.inv())
    exact_zero((wp - up) - g * (central - u) * h.inv())
    exact_zero((wp.inv() - vp.inv()) - h * (central.inv() - v.inv()) * g.inv())
    exact_zero((up - wp) * (vp.inv() - wp.inv()) - g * (u - central) * (v.inv() - central.inv()) * g.inv())
    exact_zero((up.inv() - wp.inv()) * (vp - wp) - h * (u.inv() - central.inv()) * (v - central) * h.inv())

    p, q, r, s = sp.symbols("p q r s", commutative=True)
    arbitrary = sp.Matrix([[p, q], [r, s]])
    exact_zero((arbitrary + (-I2) * arbitrary) / 2)
    exact_zero((arbitrary + arbitrary * (-I2)) / 2)
    four = (I2,) + tuple(sp.I * pauli for pauli in PAULI)
    conjugated = sum((rotation * arbitrary * rotation.inv() for rotation in four), ZERO2) / 4
    exact_zero(conjugated - sp.trace(arbitrary) * I2 / 2)
    for generator in GENERATORS:
        exact_zero(sum((sp.trace(generator * rotation * arbitrary * rotation.inv()) for rotation in four), sp.Integer(0)))

    # Exact trace invariance for every original plaquette meeting one interior vertex.
    n = 36
    origin = 0
    palette = (su2(0), su2(1), su2(2), su2(0, 5, 13), su2(1, 5, 13), su2(2, 5, 13))
    def link_matrix(bond, transformed):
        site, direction = divmod(bond, 4)
        value = palette[(site + 2 * direction) % len(palette)]
        if transformed:
            if site == origin:
                value = g * value
            if shift(site, direction, 1, n) == origin:
                value = value * g.inv()
        return value
    plaquettes = 0
    for mu, nu in itertools.combinations(range(4), 2):
        for word in clover(mu, nu):
            bonds, final = original_path(word, origin, n)
            assert final == origin
            old = I2
            new = I2
            for bond, sign in bonds:
                old_link = link_matrix(bond, False)
                new_link = link_matrix(bond, True)
                old = old * (old_link if sign > 0 else old_link.inv())
                new = new * (new_link if sign > 0 else new_link.inv())
            exact_zero(new - g * old * g.inv())
            exact_zero(sp.trace(new) - sp.trace(old))
            plaquettes += 1
    return {
        "name": "ungauge_fixed_temporal_frame_and_interior_star_centering",
        "passed": True,
        "original_incident_plaquettes": plaquettes,
        "open_fundamental_and_inverse_orders": 2,
        "adjoint_colors": 3,
        "scope": "Checks covariance and exact finite group averaging identities used in the Haar proof, not smallness of a contracted source.",
    }


def ordered_copy_group():
    symbols = sp.symbols("U0 W0 WI0 VI0 U1 W1 WI1 VI1 P0 P1 P2 P3", commutative=False)
    u0, w0, wi0, vi0, u1, w1, wi1, vi1, *payload = symbols
    states = ((u0, w0, wi0, vi0), (-u0, -w0, -wi0, -vi0),
              (u1, w1, wi1, vi1), (-u1, -w1, -wi1, -vi1))
    weights = (3, 3, 5, 5)
    a = [w - u for u, w, wi, vi in states]
    b = [p * wi for p, (u, w, wi, vi) in zip(payload, states)]
    c = [u * p for p, (u, w, wi, vi) in zip(payload, states)]
    d = [wi - vi for u, w, wi, vi in states]
    def weighted(seq, subset=range(4)):
        return sum((weights[i] * seq[i] for i in subset), sp.Integer(0))
    exact_zero(weighted(a))
    exact_zero(weighted(d))
    original = sum(weights) * weighted([a[i] * b[i] + c[i] * d[i] for i in range(4)])
    copied = sum((sp.Rational(weights[i] * weights[j], 2) *
                  ((a[i] - a[j]) * (b[i] - b[j]) + (c[i] - c[j]) * (d[i] - d[j]))
                  for i in range(4) for j in range(4)), sp.Integer(0))
    exact_zero(original - copied)
    # Without the stars, disconnected products must remain in their original order.
    subset = (0, 2)
    uncentered = sum(weights[i] for i in subset) * weighted([a[i] * b[i] + c[i] * d[i] for i in range(4)], subset)
    uncentered_copies = sum((sp.Rational(weights[i] * weights[j], 2) *
                            ((a[i] - a[j]) * (b[i] - b[j]) + (c[i] - c[j]) * (d[i] - d[j]))
                            for i in subset for j in subset), sp.Integer(0))
    disconnected = weighted(a, subset) * weighted(b, subset) + weighted(c, subset) * weighted(d, subset)
    exact_zero(uncentered - uncentered_copies - disconnected)
    assert sp.expand(disconnected) != 0
    wrong_b = [wi * p for p, (u, w, wi, vi) in zip(payload, states)]
    wrong = sum((sp.Rational(weights[i] * weights[j], 2) *
                 ((a[i] - a[j]) * (wrong_b[i] - wrong_b[j]) + (c[i] - c[j]) * (d[i] - d[j]))
                 for i in range(4) for j in range(4)), sp.Integer(0))
    assert sp.expand(original - wrong) != 0
    return {
        "name": "universal_ordered_two_copy_and_disconnected_products",
        "passed": True,
        "noncommutative_payloads": 4,
        "ordered_error_terms": 2,
        "wrong_source_order_rejected": True,
        "uncentered_disconnected_products_required": True,
        "scope": "Universal free-algebra identity; payloads represent whole sources, never absolute values or conditional signed denominators.",
    }


def grassmann_add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for mask, coefficient in polynomial.items():
            result[mask] = result.get(mask, 0) + coefficient
    return {mask: sp.expand(coefficient) for mask, coefficient in result.items() if sp.expand(coefficient) != 0}


def grassmann_scale(polynomial, coefficient):
    return {mask: sp.expand(coefficient * value) for mask, value in polynomial.items() if sp.expand(coefficient * value) != 0}


def grassmann_multiply(left, right):
    result = {}
    for first, first_value in left.items():
        for second, second_value in right.items():
            if first & second:
                continue
            inversions = sum((second & ((1 << bit) - 1)).bit_count() for bit in range(4) if first & (1 << bit))
            mask = first | second
            result[mask] = result.get(mask, 0) + (-1)**inversions * first_value * second_value
    return {mask: sp.expand(value) for mask, value in result.items() if sp.expand(value) != 0}


def grassmann_derivative(polynomial, parameter):
    return {mask: sp.diff(value, parameter) for mask, value in polynomial.items() if sp.diff(value, parameter) != 0}


def response_group():
    payload = sp.symbols("P0 P1 P2", commutative=False)
    response = sp.symbols("DP0 DP1 DP2", commutative=False)
    scores = sp.symbols("s0 s1 s2", commutative=True)
    common = sp.Symbol("common_exterior_score", commutative=True)
    weights = (2, 3, 5)
    total = sum(weights)
    numerator = sum((weights[i] * payload[i] for i in range(3)), sp.Integer(0))
    numerator_prime = sum((weights[i] * (response[i] - scores[i] * payload[i]) for i in range(3)), sp.Integer(0))
    normalizer_prime = -sum(weights[i] * scores[i] for i in range(3))
    covariance = sum((sp.Rational(weights[i] * weights[j], 2) *
                      (payload[i] - payload[j]) * (scores[i] - scores[j])
                      for i in range(3) for j in range(3)), sp.Integer(0))
    expected = total * sum((weights[i] * response[i] for i in range(3)), sp.Integer(0)) - covariance
    exact_zero(total * numerator_prime - numerator * normalizer_prime - expected)
    exact_zero(covariance.subs({scores[i]: scores[i] + common for i in range(3)}, simultaneous=True) - covariance)
    assert sp.expand(covariance) != 0

    parameter = sp.Symbol("z", commutative=True)
    pairs = tuple(itertools.combinations(range(4), 2))
    quadratic = {(1 << i) | (1 << j): (index + 1) + (index + 2) * parameter
                 for index, (i, j) in enumerate(pairs)}
    density = grassmann_add({0: 1}, grassmann_scale(quadratic, -1),
                            grassmann_scale(grassmann_multiply(quadratic, quadratic), sp.Rational(1, 2)))
    first = {1 << index: 2 * index + 1 + (index**2 + 1) * parameter for index in range(4)}
    second = {1 << index: index + 2 + (3 * index + 1) * parameter for index in range(4)}
    ordered = grassmann_multiply(first, second)
    original = grassmann_multiply(density, ordered)
    contact = grassmann_add(grassmann_multiply(grassmann_derivative(first, parameter), second),
                            grassmann_multiply(first, grassmann_derivative(second, parameter)))
    four_gluino = grassmann_scale(grassmann_multiply(ordered, grassmann_derivative(quadratic, parameter)), -1)
    complete_response = grassmann_multiply(density, grassmann_add(contact, four_gluino))
    assert grassmann_derivative(original, parameter) == complete_response
    assert four_gluino.get(15, 0) != 0
    assert grassmann_multiply(density, grassmann_multiply(second, first)) == grassmann_scale(original, -1)
    q = quadratic
    pfaffian = q[3] * q[12] - q[5] * q[10] + q[9] * q[6]
    exact_zero(density[15] - pfaffian)
    return {
        "name": "exterior_normalization_and_complete_Berezin_density_response",
        "passed": True,
        "quadrature_histories_for_universal_response": 3,
        "complete_finite_Grassmann_generators": 4,
        "antisymmetric_quadratic_entries_retained": len(pairs),
        "four_gluino_coefficient": str(sp.expand(four_gluino[15])),
        "both_odd_source_orders_checked": True,
        "scope": "Exact algebraic response and full finite Grassmann fixture; not a substitute for the original full-volume Berezin integral.",
    }


def multiply_jets(first, second):
    return (first[0] * second[0],
            first[1] * second[0] + first[0] * second[1],
            first[2] * second[0] + 2 * first[1] * second[1] + first[0] * second[2])


def casimir_group():
    u, w, v = su2(0), su2(1), su2(2, 5, 13)
    ub, wb, vb = su2(1, 5, 13), su2(2), su2(0, 5, 13)
    outgoing_laplacian = ZERO2
    incoming_laplacian = ZERO2
    for generator in GENERATORS:
        wjet = (w, generator * w, generator**2 * w)
        wijet = (w.inv(), -w.inv() * generator, w.inv() * generator**2)
        first = (u - wjet[0], -wjet[1], -wjet[2])
        second = (v.inv() - wijet[0], -wijet[1], -wijet[2])
        result = multiply_jets(first, second)
        exact_zero(result[1] - (u * w.inv() * generator - generator * w * v.inv()))
        outgoing_laplacian += result[2]
        wbjet = (wb, generator * wb, generator**2 * wb)
        wbijet = (wb.inv(), -wb.inv() * generator, wb.inv() * generator**2)
        first_b = (ub.inv() - wbijet[0], -wbijet[1], -wbijet[2])
        second_b = (vb - wbjet[0], -wbjet[1], -wbjet[2])
        result_b = multiply_jets(first_b, second_b)
        exact_zero(result_b[1] - (-ub.inv() * generator * wb + wb.inv() * generator * vb))
        incoming_laplacian += result_b[2]
    exact_zero(outgoing_laplacian - sp.Rational(3, 4) * (u * w.inv() + w * v.inv()))
    exact_zero(incoming_laplacian - sp.Rational(3, 4) * (ub.inv() * wb + wb.inv() * vb))
    for generator in GENERATORS:
        native_laplacian = -sp.trace(generator * (outgoing_laplacian - incoming_laplacian)) / 2
        electric = -sp.trace(generator * (w * u.inv() + v * w.inv() + ub.inv() * wb + wb.inv() * vb)) / 2
        exact_zero(native_laplacian + sp.Rational(3, 4) * electric)

    electric, magnetic, long, bessel = sp.symbols("electric magnetic long bessel_ratio")
    whole = electric + (1 - bessel) * magnetic + long
    full_laplacian = -6 * electric - 6 * (1 - bessel) * magnetic - sp.Rational(15, 2) * long
    exact_zero(full_laplacian + sp.Rational(15, 2) * whole - sp.Rational(3, 2) * (electric + (1 - bessel) * magnetic))
    normalized_residual = -sp.Rational(2, 15) * (full_laplacian + sp.Rational(3, 2) * bessel * magnetic - sp.Rational(3, 2) * (electric + magnetic))
    exact_zero(normalized_residual - whole)
    one_source_only = -3 * electric - 3 * (1 - bessel) * magnetic - sp.Rational(9, 2) * long
    assert sp.expand(one_source_only - full_laplacian) != 0
    return {
        "name": "native_central_and_full_original_link_Casimir_force_coefficients",
        "passed": True,
        "original_generators": 3,
        "bond_orientations": 2,
        "central_electric_coefficient": "-3/4",
        "central_magnetic_coefficient": "-3*(1-I2/I1)",
        "full_two_source_native_eigenvalue": "-15/2",
        "current_magnetic_completion_coefficient": "3/2",
        "force_residual_coefficient": "-2/15",
        "omitting_opposite_source_response_rejected": True,
        "scope": "Exact coefficient identities and original path audit; no bound on the surviving signed force/source response.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    groups = [geometry_group(), gauge_centering_group(), ordered_copy_group(), response_group(), casimir_group()]
    receipt = {
        "schema": "joint-conditional-haar-exact-checks-v1",
        "input_commit": "75d13e5d1a19dd5830762c0c648e2f8fa5a73e82",
        "input_tree": "ba328d444276770825d98f8260fb210a4b04d7ca",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/conditional_haar_block",
        "human_operator": "Li Botao",
        "exact_check_groups": len(groups),
        "all_passed": all(group["passed"] for group in groups),
        "groups": groups,
        "proof_sha256": hashlib.sha256(IDENTITY.read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "sympy_version": sp.__version__,
        "full_interacting_N36_integral_executed": False,
        "current_relative_estimate_proved": False,
        "scientific_score_change": "0",
        "command": "python3 -I -B n1/research/cliff40_20261126/15/b08_joint_haar_block_20261129/conditional/verify_joint_conditional_haar.py --write-receipt",
    }
    output = json.dumps(receipt, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    if args.write_receipt:
        RECEIPT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
