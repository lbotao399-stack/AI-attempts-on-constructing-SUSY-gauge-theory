#!/usr/bin/env python3
"""Exact algebra certificates for joint_density_norm.md.

Checks complete Gaussian identities, including odd monomials and singular
vacuum examples; exact connected-support regrouping; and a noncommutative
finite-group counterpart of the conditional Haar identity. This does not
replace the analytic, volume-independent bounds proved in the note.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp


def clean(p):
    return {m: sp.simplify(c) for m, c in p.items() if sp.simplify(c) != 0}


def add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            out[m] = out.get(m, 0) + c
    return clean(out)


def scale(p, c):
    return clean({m: c * v for m, v in p.items()})


def mul(p, q):
    out = {}
    for a, ca in p.items():
        for b, cb in q.items():
            if set(a) & set(b):
                continue
            inversions = sum(x > y for x in a for y in b)
            key = tuple(sorted(a + b))
            out[key] = out.get(key, 0) + (-1) ** inversions * ca * cb
    return clean(out)


def exp_nilpotent(p, dimension):
    assert () not in p
    out = {(): sp.Integer(1)}
    term = {(): sp.Integer(1)}
    for k in range(1, dimension + 1):
        term = scale(mul(term, p), sp.Rational(1, k))
        if not term:
            break
        out = add(out, term)
    return out


def variable(i):
    return {(i,): sp.Integer(1)}


def ordered_product(ps):
    out = {(): sp.Integer(1)}
    for p in ps:
        out = mul(out, p)
    return out


def integrate_first(p, count):
    """Orientation: integral exp(-chi^T A chi/2)=Pf(A)."""
    assert count % 2 == 0
    out = {}
    required = tuple(range(count))
    for m, c in p.items():
        if m[:count] == required:
            key = m[count:]
            out[key] = out.get(key, 0) + (-1) ** (count // 2) * c
    return clean(out)


def pfaffian(a):
    if not a:
        return sp.Integer(1)
    assert len(a) % 2 == 0
    if len(a) == 2:
        return a[0][1]
    total = 0
    for j in range(1, len(a)):
        rest = [k for k in range(1, len(a)) if k != j]
        total += (-1) ** (j + 1) * a[0][j] * pfaffian(
            [[a[i][k] for k in rest] for i in rest]
        )
    return sp.simplify(total)


def gaussian_certificate():
    x = [variable(i) for i in range(4)]
    y = [variable(4 + i) for i in range(2)]
    charge = sp.diag(sp.Matrix([[0, 1], [-1, 0]]), sp.Matrix([[0, 1], [-1, 0]]))
    q = sp.Matrix([[sp.Rational(3, 5), 0, sp.Rational(4, 5), 0],
                   [0, sp.Rational(3, 5), 0, sp.Rational(4, 5)]])
    assert q * q.T == sp.eye(2)
    assert q * charge.inv() * q.T == sp.Matrix([[0, -1], [1, 0]])
    qx = [add(*(scale(x[j], q[i, j]) for j in range(4))) for i in range(2)]
    difference = [add(y[i], scale(qx[i], -1 / sp.sqrt(3))) for i in range(2)]
    exponent = add(scale(mul(x[0], x[1]), -2),
                   scale(mul(x[2], x[3]), -2),
                   scale(mul(difference[0], difference[1]), -3))
    joint = scale(exp_nilpotent(exponent, 6), sp.Rational(1, 12))
    coarse_reference = scale(exp_nilpotent(scale(mul(y[0], y[1]), -2), 2), sp.Rational(1, 2))
    covariance = (sp.eye(4) / 2 - q.T * q / 6) * charge.inv()
    means = [add(*(scale(y[j], q[j, i] / sp.sqrt(3)) for j in range(2))) for i in range(4)]
    assert covariance.det() != 0
    eigenvalues = (sp.eye(4) / 2 - q.T * q / 6).eigenvals()
    assert eigenvalues == {sp.Rational(1, 2): 2, sp.Rational(1, 3): 2}

    def conditional_monomial(indices):
        answer = {}
        for contracted_count in range(0, len(indices) + 1, 2):
            for chosen in combinations(range(len(indices)), contracted_count):
                chosen = set(chosen)
                contracted = [indices[k] for k in sorted(chosen)]
                remainder = [indices[k] for k in range(len(indices)) if k not in chosen]
                sign = (-1) ** sum(i < j for i in chosen for j in range(len(indices)) if j not in chosen)
                minor = [[covariance[i, j] for j in contracted] for i in contracted]
                answer = add(answer, scale(ordered_product(means[i] for i in remainder), sign * pfaffian(minor)))
        return answer

    tested = 0
    for degree in range(5):
        for indices in combinations(range(4), degree):
            lhs = integrate_first(mul(joint, ordered_product(x[i] for i in indices)), 4)
            rhs = mul(coarse_reference, conditional_monomial(indices))
            assert clean(add(lhs, scale(rhs, -1))) == {}, (indices, lhs, rhs)
            tested += 1
    assert tested == 16

    fine_reference = scale(exp_nilpotent(add(scale(mul(x[0], x[1]), -2),
                                            scale(mul(x[2], x[3]), -2)), 4), sp.Rational(1, 4))
    # This is precisely the relative Gaussian for D=diag(0,0,2,2).
    singular_relative_density = add({(): sp.Integer(1)}, scale(mul(x[0], x[1]), 2))
    vacuum = integrate_first(mul(fine_reference, singular_relative_density), 4)
    saturated = integrate_first(mul(mul(fine_reference, singular_relative_density), mul(x[0], x[1])), 4)
    assert vacuum == {}
    assert saturated == {(): -sp.Rational(1, 2)}
    coarse_density = integrate_first(mul(joint, singular_relative_density), 4)
    coarse_vacuum = integrate_first({tuple(i - 4 for i in m): c for m, c in coarse_density.items()}, 2)
    assert coarse_vacuum == {}
    assert coarse_density != {}

    # Source coefficients follow from the monomial basis check; this also checks
    # their left ordering directly with two independent external odd generators.
    eta = [variable(6), variable(7)]
    source_factor = exp_nilpotent(add(mul(eta[0], x[0]), mul(eta[1], x[1])), 8)
    lhs_source = integrate_first(mul(mul(joint, singular_relative_density), source_factor), 4)
    direct_fine_source = integrate_first(mul(mul(fine_reference, singular_relative_density), source_factor), 4)
    # Integrate the retained two variables, preserving external source order.
    lhs_shift = {tuple(i - 4 for i in m): c for m, c in lhs_source.items()}
    lhs_final = {tuple(i + 4 for i in m): c for m, c in integrate_first(lhs_shift, 2).items()}
    assert lhs_final == direct_fine_source
    assert direct_fine_source.get((6, 7)) == sp.Rational(1, 2)
    return {
        "old_monomials_checked": tested,
        "conditional_covariance_factors": {"1/3": 2, "1/2": 2},
        "singular_relative_density": "1+2*x0*x1; D=diag(0,0,2,2)",
        "vacuum_coefficient": "0",
        "saturated_integral": "-1/2",
        "left_source_eta0_eta1_coefficient": "1/2",
        "nonzero_coarse_density_with_zero_vacuum": {str(k): str(v) for k, v in coarse_density.items()},
    }


def families(supports):
    out = []
    def visit(start, occupied, selected):
        out.append(tuple(selected))
        for j in range(start, len(supports)):
            if occupied.isdisjoint(supports[j]):
                visit(j + 1, occupied | supports[j], selected + [j])
    visit(0, frozenset(), [])
    return out


def components(labels, support_of):
    pending = set(labels)
    answer = []
    while pending:
        first = min(pending)
        pending.remove(first)
        component = {first}
        frontier = [first]
        while frontier:
            current = frontier.pop()
            new = {j for j in pending if not support_of(current).isdisjoint(support_of(j))}
            pending -= new
            component |= new
            frontier.extend(new)
        answer.append(tuple(sorted(component)))
    return answer


def poly_add(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, Fraction(0)) + c
    return {m: c for m, c in r.items() if c}


def poly_mul(p, q):
    r = {}
    for a, ca in p.items():
        for b, cb in q.items():
            monomial = tuple(sorted(a + b))
            r[monomial] = r.get(monomial, Fraction(0)) + ca * cb
    return {m: c for m, c in r.items() if c}


def density_of_activities(activity):
    supports = sorted(activity, key=lambda x: tuple(sorted(x)))
    answer = {}
    for family in families(supports):
        term = {(): Fraction(1)}
        for j in family:
            term = poly_mul(term, activity[supports[j]])
        answer = poly_add(answer, term)
    return answer


def reblocking_certificate():
    supports = [frozenset(range(i, j + 1)) for i in range(6) for j in range(i, 6)]
    images = [frozenset(x // 3 for x in s) for s in supports]
    fine_families = families(supports)

    @lru_cache(None)
    def integrated_weight(family):
        total = Fraction(0)
        for signs in product((-1, 1), repeat=2):
            term = Fraction(1)
            for j in family:
                # Nontrivial common block dependence: independent Haar-like signs
                # are averaged only AFTER multiplying activities in the component.
                value = Fraction(1)
                for b in images[j]:
                    value += Fraction(j + 1, 31 + b) * signs[b]
                if len(images[j]) == 2:
                    value += Fraction(1, 7) * signs[0] * signs[1]
                term *= value
            total += term / 4
        return total

    direct = {family: integrated_weight(family) for family in fine_families}
    coarse_activity = {}
    component_count = 0
    for family in fine_families:
        if not family:
            continue
        parts = components(family, lambda j: images[j])
        if len(parts) != 1:
            continue
        union = frozenset().union(*(images[j] for j in family))
        coarse_activity.setdefault(union, {})[family] = integrated_weight(family)
        component_count += 1
    reconstructed = density_of_activities(coarse_activity)
    assert direct == reconstructed
    # Integration is not multiplicative when the coarse images overlap.
    witness = next((i, j) for i, j in combinations(range(len(supports)), 2)
                   if supports[i].isdisjoint(supports[j]) and images[i] & images[j]
                   and integrated_weight((i, j)) != integrated_weight((i,)) * integrated_weight((j,)))
    return {"fine_sites": 6, "coarse_cells": 2, "fine_polymers": len(supports),
            "disjoint_fine_families": len(fine_families),
            "connected_coarse_image_families": component_count,
            "exact_formal_coefficients_checked": len(direct),
            "nonmultiplicative_same_cell_witness": list(witness)}


def product_certificate():
    supports = [frozenset(range(i, j + 1)) for i in range(4) for j in range(i, 4)]
    one_color = families(supports)
    count = len(supports)
    all_supports = supports + supports
    direct = {}
    activity = {}
    connected = 0
    for first in one_color:
        for second in one_color:
            family = tuple(sorted(first + tuple(j + count for j in second)))
            direct[family] = Fraction(1)
            if not family:
                continue
            if len(components(family, lambda j: all_supports[j])) != 1:
                continue
            union = frozenset().union(*(all_supports[j] for j in family))
            activity.setdefault(union, {})[family] = Fraction(1)
            connected += 1
    reconstructed = density_of_activities(activity)
    assert direct == reconstructed
    return {"fine_sites": 4, "polymers_per_color": count,
            "families_per_color": len(one_color),
            "connected_colored_families": connected,
            "exact_formal_coefficients_checked": len(direct)}


# The eight unit quaternions form a noncommutative compact-group analogue.
# Elements are signed basis units: (sign, index), index 0=1,1=i,2=j,3=k.
Q8 = [(sign, index) for sign in (-1, 1) for index in range(4)]
IDENTITY = (1, 0)
BASIS_PRODUCT = {
    (1, 2): (1, 3), (2, 3): (1, 1), (3, 1): (1, 2),
    (2, 1): (-1, 3), (3, 2): (-1, 1), (1, 3): (-1, 2),
}


def quaternion_mul(a, b):
    sa, ia = a
    sb, ib = b
    if ia == 0:
        return sa * sb, ib
    if ib == 0:
        return sa * sb, ia
    if ia == ib:
        return -sa * sb, 0
    sign, index = BASIS_PRODUCT[ia, ib]
    return sa * sb * sign, index


def quaternion_inv(a):
    sign, index = a
    return (sign, index) if index == 0 else (-sign, index)


def quaternion_product(xs):
    result = IDENTITY
    for x in xs:
        result = quaternion_mul(result, x)
    return result


def haar_certificate():
    coarse = [(1, 1), (1, 2)]
    constrained = [tuple(p for p in product(Q8, repeat=3) if quaternion_product(p) == value)
                   for value in coarse]
    solved = [tuple((a, b, quaternion_mul(quaternion_inv(quaternion_mul(a, b)), value))
                    for a, b in product(Q8, repeat=2)) for value in coarse]
    assert all(set(a) == set(b) and len(a) == 64 for a, b in zip(constrained, solved))
    assert quaternion_mul((1, 1), (1, 2)) != quaternion_mul((1, 2), (1, 1))

    def weight(a, b):
        return (2 + int(quaternion_mul(a[0], b[1]) == (1, 1))
                + 3 * int(quaternion_mul(a[1], b[0]) == (1, 2)))
    direct = Fraction(sum(weight(a, b) for a in constrained[0] for b in constrained[1]), 64 ** 2)
    factorized_reference = Fraction(sum(weight(a, b) for a in solved[0] for b in solved[1]), 64 ** 2)
    assert direct == factorized_reference
    # Reference fibers factor; a cross-block physical weight generally does not.
    rows = [(a, b, 1 + int(a[0] == b[0])) for a in solved[0] for b in solved[1]]
    normalization = sum(w for a, b, w in rows)
    p_a = Fraction(sum(w for a, b, w in rows if a[0] == IDENTITY), normalization)
    p_b = Fraction(sum(w for a, b, w in rows if b[0] == IDENTITY), normalization)
    p_ab = Fraction(sum(w for a, b, w in rows if a[0] == b[0] == IDENTITY), normalization)
    assert p_a == p_b == Fraction(1, 8)
    assert p_ab == Fraction(1, 36)
    assert p_ab - p_a * p_b == Fraction(7, 576)
    return {"group_order": 8, "fiber_size_per_path": 64,
            "ordered_coarse_products": ["i", "j"],
            "cross_block_weight_average": str(direct),
            "reweighted_joint_probability": str(p_ab),
            "product_of_reweighted_marginals": str(p_a * p_b),
            "reweighted_covariance": str(p_ab - p_a * p_b)}


def main():
    results = {"gaussian": gaussian_certificate(),
               "reblocking": reblocking_certificate(),
               "colored_product": product_certificate(),
               "conditional_haar": haar_certificate()}
    output = Path(__file__).with_name("norm_certificate_results.json")
    output.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))
    print("All exact algebra certificates passed.")


if __name__ == "__main__":
    main()
