#!/usr/bin/env python3
"""Exact finite controls for the actual bare local-reweight theorem.

These controls use all centered paths and full spin/color matrices. They
do not replace the analytic all-volume proof or certify a full invoice.
"""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path

import sympy as sp


I3 = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
Z3 = tuple(tuple(F(0) for _ in range(3)) for _ in range(3))


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(ar, br)) for ar, br in zip(a, b))


def scale(a, t):
    return tuple(tuple(t*x for x in row) for row in a)


def transpose(a):
    return tuple(zip(*a))


def multiply(a, b):
    return tuple(tuple(sum((a[i][k]*b[k][j] for k in range(3)), F(0))
                       for j in range(3)) for i in range(3))


def rotation(axis, c, s):
    assert c*c+s*s == 1
    a = [list(row) for row in I3]
    i, j = (axis+1) % 3, (axis+2) % 3
    a[i][i], a[i][j], a[j][i], a[j][j] = c, -s, s, c
    out = tuple(tuple(row) for row in a)
    assert multiply(out, transpose(out)) == I3
    assert sp.Matrix(out).det() == 1
    return out


ROTATIONS = (
    rotation(0, F(3, 5), F(4, 5)),
    rotation(1, F(5, 13), F(12, 13)),
    rotation(2, F(8, 17), F(15, 17)),
    I3,
)
EXTRA = rotation(2, F(0), F(1))


def step(point, axis, sign, period=None):
    out = list(point)
    out[axis] += sign
    if period is not None:
        out[axis] %= period
    return tuple(out)


def geometry():
    """An even, divisible-by-four, actual ratio-three periodic geometry."""
    period = 12
    owners = {}
    paths = 0
    seam_reads = 0
    for center in product(range(0, period, 3), repeat=4):
        sites = {tuple((x+y) % period for x, y in zip(center, offset))
                 for offset in product((-1, 0, 1), repeat=4)}
        assert len(sites) == 81
        cell_paths = 0
        for endpoint in product((-1, 0, 1), repeat=4):
            for order in permutations(mu for mu in range(4) if endpoint[mu]):
                point = center
                for mu in order:
                    sign = endpoint[mu]
                    nxt = step(point, mu, sign, period)
                    origin = point if sign == 1 else nxt
                    link = origin, mu
                    assert point in sites and nxt in sites
                    owners.setdefault(link, set()).add(center)
                    assert len(owners[link]) == 1
                    seam_reads += int(mu == 0 and origin[0] == period-1)
                    point = nxt
                assert point == tuple((x+y) % period
                                      for x, y in zip(center, endpoint))
                cell_paths += 1
        assert cell_paths == 633
        paths += cell_paths
    assert paths == 633*4**4
    assert len(owners) == 216*4**4
    total_links = 4*period**4
    assert total_links-len(owners) == 27648
    assert seam_reads > 0
    return {
        "fine_sides": [period]*4,
        "coarse_sides": [period//3]*4,
        "cells": 4**4,
        "all_shortest_paths": paths,
        "paths_per_cell": 633,
        "used_positive_links": len(owners),
        "unused_cross_cell_positive_links": total_links-len(owners),
        "maximum_cells_per_link": max(map(len, owners.values())),
        "thermal_seam_path_reads": seam_reads,
        "all_path_vertices_inside_their_own_disjoint_cell": True,
    }


def raw_q(changed=None):
    """The center-zero cell, including the actual negative-time seam."""
    blocks = []
    path_count = 0
    changed_reads = 0
    for endpoint in product((-1, 0, 1), repeat=4):
        orders = list(permutations(mu for mu in range(4) if endpoint[mu]))
        mean = Z3
        for order in orders:
            point = (0, 0, 0, 0)
            transport = I3
            for mu in order:
                sign = endpoint[mu]
                nxt = step(point, mu, sign)
                origin = point if sign == 1 else nxt
                r = ROTATIONS[mu]
                if (origin, mu) == changed:
                    r = multiply(EXTRA, r)
                    changed_reads += 1
                if sign == -1:
                    r = transpose(r)
                if mu == 0 and origin[0] == -1:
                    r = scale(r, F(-1))
                transport = multiply(transport, r)
                point = nxt
            assert point == endpoint
            mean = add(mean, scale(transport, F(1, len(orders))))
            path_count += 1
        blocks.append(scale(mean, F(1, 9)))
    assert path_count == 633
    q = sp.Matrix([[blocks[site][i][a] for site in range(81)
                    for a in range(3)] for i in range(3)])
    return q, changed_reads


def principal_minors_nonnegative(a):
    assert a == a.T
    for order in range(1, a.rows+1):
        for indices in combinations(range(a.rows), order):
            assert a.extract(indices, indices).det() >= 0


def q_updates():
    q, zero_reads = raw_q()
    assert zero_reads == 0
    principal_minors_nonnegative(sp.eye(3)-q*q.T)
    fixtures = [
        (((0, 0, 0, 0), 0), "center_forward_time"),
        (((-1, 0, 0, 0), 0), "negative_time_thermal_seam"),
        (((0, -1, 1, 0), 1), "off_center_internal_space"),
        (((1, 0, 0, 0), 0), "cross_cell_unused"),
    ]
    out = []
    for link, name in fixtures:
        qp, reads = raw_q(link)
        principal_minors_nonnegative(sp.eye(3)-qp*qp.T)
        w = q.col_join(qp)
        _, pivot_columns = w.rref()
        rank_w = len(pivot_columns)
        basis = w[:, list(pivot_columns)]
        _, pivot_rows = basis.T.rref()
        pivot_rows = list(pivot_rows)
        coordinates = basis[pivot_rows, :].inv()*w[pivot_rows, :]
        assert basis*coordinates == w
        form = sp.diag(-1, -1, -1, 1, 1, 1)
        reduced = basis.T*form*basis
        rank_color_update = reduced.rank()
        assert rank_color_update <= 6
        if name == "cross_cell_unused":
            assert reads == 0 and qp == q and rank_color_update == 0
        else:
            assert reads > 0 and qp != q
        # W=B X, X has full row rank, so rank(W^T J W)=rank(B^T J B).
        assert coordinates.rank() == rank_w
        out.append({
            "fixture": name,
            "path_reads_of_changed_link": reads,
            "raw_q_color_shape": [3, 243],
            "two_q_row_span_rank": rank_w,
            "exact_color_gram_update_rank": rank_color_update,
            "full_four_spin_gram_update_rank": 4*rank_color_update,
            "row_span_factorization_checked_all_243_color_columns": True,
            "both_raw_blocks_are_contractions_by_exact_principal_minors": True,
        })
    return out


def spin_link_updates():
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.kronecker_product(sigma[2], sp.eye(2))]
    gamma += [-sp.kronecker_product(sigma[1], a) for a in sigma]
    charge = sp.kronecker_product(sigma[0], sp.I*sigma[1])
    full_charge = sp.kronecker_product(sp.eye(2), charge, sp.eye(3))
    fixtures = []
    for mu in range(4):
        r = sp.Matrix(ROTATIONS[mu])
        rp = sp.Matrix(multiply(EXTRA, ROTATIONS[mu]))
        dr = rp-r
        assert dr.rank() == 2
        plus, minus = (sp.eye(4)+gamma[mu])/2, (sp.eye(4)-gamma[mu])/2
        assert plus.rank() == minus.rank() == 2
        assert plus*minus == sp.zeros(4)
        for seam_sign in (1, -1):
            forward = -seam_sign*sp.kronecker_product(minus, dr)
            backward = -seam_sign*sp.kronecker_product(plus, dr.T)
            d = sp.zeros(12).row_join(forward).col_join(
                backward.row_join(sp.zeros(12)))
            assert d.rank() == 8
            skew = full_charge*d
            assert skew+skew.T == sp.zeros(24)
            fixtures.append({
                "axis": mu,
                "fixed_seam_sign": seam_sign,
                "full_two_site_spin_color_dimension": 24,
                "adjoint_difference_rank": 2,
                "projector_ranks": [2, 2],
                "Wilson_link_update_rank": 8,
                "Majorana_skewness_checked": True,
            })
    return fixtures


def coeff_norm(poly):
    # Twelve retained fields and twelve original source generators.
    return sum((abs(value)*F(2)**((mask & ((1 << 12)-1)).bit_count())
                *F(3, 2)**((mask >> 12).bit_count()+degree)
                for (mask, degree), value in poly.items()), F(0))


def conditional_controls():
    cases = 0
    coefficients = 0
    scalar = 973**16
    for exterior in range(3):
        weights = [F((i+1)*(i+2)+exterior) for i in range(8)]
        total = sum(weights)
        p = [x/total for x in weights]
        factors = [F(1)+(F(scalar)-1)*F((5*i+exterior) % 9, 8)
                   for i in range(8)]
        normalizer = sum(pi*fi for pi, fi in zip(p, factors))
        tilted = [pi*fi/normalizer for pi, fi in zip(p, factors)]
        ratio = max(factors)/min(factors)
        assert sum(tilted) == 1 and ratio <= scalar
        for pi, qi in zip(p, tilted):
            assert pi/ratio <= qi <= ratio*pi
        # All eight simultaneous-warning patterns under a correlated law.
        for warning_mask in range(8):
            event = [i for i in range(8) if i & warning_mask == warning_mask]
            event0, eventf = sum(p[i] for i in event), sum(tilted[i] for i in event)
            assert event0/ratio <= eventf <= ratio*event0
            cases += 1
        polys = []
        for i in range(8):
            polynomial = {(0, 0): F(1)}
            for a, b in combinations(range(24), 2):
                polynomial[((1 << a)+(1 << b), (a+2*b) % 3)] = F(
                    (-1)**(i+a)*(i+1)*(b+1), 7+a+b)
            # Preserve a saturated source/field coefficient and commuting tag.
            polynomial[((1 << 24)-1, 2)] = F((-1)**i, i+1)
            polys.append(polynomial)
        keys = set().union(*(poly.keys() for poly in polys))
        expectation = {key: sum(tilted[i]*polys[i].get(key, F(0))
                                for i in range(8)) for key in keys}
        assert coeff_norm(expectation) <= ratio*sum(
            p[i]*coeff_norm(polys[i]) for i in range(8))
        coefficients += sum(map(len, polys))
    # A marginal-product shortcut is false for this positive correlated law.
    p = [F(4, 10), F(1, 10), F(1, 10), F(4, 10)]
    assert p[3] > (p[1]+p[3])*(p[2]+p[3])
    return {
        "exterior_fibers": 3,
        "joint_event_cases": cases,
        "full_exterior_generators": 24,
        "retained_generators": 12,
        "original_source_generators": 12,
        "complete_input_coefficients": coefficients,
        "commuting_source_degrees": [0, 1, 2],
        "saturated_coefficients_retained": True,
        "one_oscillation_normalization_checked": True,
        "product_of_warning_marginals_negative_control": True,
    }


def constants():
    assert F(1, 108)*108 == 1
    assert 1+9*108 == 973
    assert 8+24 == 32 and F(32, 2) == 16
    assert 263*F(1, 113616) == F(1, 432)
    assert 108*F(1, 432) == F(1, 4)
    assert 2*F(1, 227232) == F(1, 113616)
    general = []
    for block in (3, 5, 7, 9, 27):
        inverse_gap = F(block**3*(block**2-1), 2)
        determinant_base = 1+9*inverse_gap
        assert determinant_base >= 973
        general.append({"odd_ratio": block,
                        "inverse_gap": str(inverse_gap),
                        "local_determinant_base": str(determinant_base)})
    return {"ratio_three_determinant_base": 973,
            "rank_per_link_bound": 32,
            "Pfaffian_exponent_per_link_bound": 16,
            "complex_relative_error": "1/4",
            "general_odd_ratio_constants": general}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = {
        "status": "PASS",
        "arithmetic": "Exact rational and Gaussian-rational arithmetic; no floating samples",
        "sympy_version": sp.__version__,
        "geometry": geometry(),
        "full_spin_color_link_updates": spin_link_updates(),
        "actual_raw_Q_updates": q_updates(),
        "normalization_and_complete_sources": conditional_controls(),
        "constants": constants(),
        "scope": "Finite identities only; analytic all-volume and invoice claims are in the proof",
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256(Path(__file__).with_name(
            "local_pfaffian_reweight_and_invoice.md").read_bytes()).hexdigest(),
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": result["status"],
                      "all_shortest_paths": result["geometry"]["all_shortest_paths"],
                      "full_spin_color_updates": len(result["full_spin_color_link_updates"]),
                      "Q_update_fixtures": len(result["actual_raw_Q_updates"]),
                      "complete_input_coefficients": result["normalization_and_complete_sources"]["complete_input_coefficients"]}))


if __name__ == "__main__":
    main()
