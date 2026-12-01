#!/usr/bin/env python3
"""Exact finite controls for the complete twelve-coordinate Hessian.

No finite test replaces the analytic marked-kernel or all-compact bounds.
Only Python's standard library is used. Run --write to regenerate, or
--check to compare the deterministic certificate.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

ZERO = (F(0), F(0), F(0), F(0))
ONE = (F(1), F(0), F(0), F(0))


def padd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def pneg(a):
    return tuple(-x for x in a)


def pmul(a, b):
    # Basis 1,s,t,st, with s*s=t*t=0.
    return (a[0] * b[0],
            a[0] * b[1] + a[1] * b[0],
            a[0] * b[2] + a[2] * b[0],
            a[0] * b[3] + a[1] * b[2] +
            a[2] * b[1] + a[3] * b[0])


def zero(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    n = len(a)
    return [[sum((a[i][k] * b[k][j] for k in range(n)), F(0))
             for j in range(n)] for i in range(n)]


def chain(*matrices):
    out = matrices[0]
    for a in matrices[1:]:
        out = mul(out, a)
    return out


def inverse(a):
    n = len(a)
    aug = [row[:] + ident for row, ident in zip(a, eye(n))]
    for k in range(n):
        pivot = next(i for i in range(k, n) if aug[i][k])
        aug[k], aug[pivot] = aug[pivot], aug[k]
        fac = aug[k][k]
        aug[k] = [x / fac for x in aug[k]]
        for i in range(n):
            if i != k:
                fac = aug[i][k]
                aug[i] = [x - fac * y for x, y in zip(aug[i], aug[k])]
    return [row[n:] for row in aug]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def norm(a):
    # Max of absolute row and column sums bounds the Euclidean norm.
    return max(max(sum(abs(x) for x in row) for row in a),
               max(sum(abs(x) for x in row) for row in transpose(a)))


def lift(a):
    # Full 12-coordinate C-compatible operator, no discarded entries.
    n = len(a)
    out = zero(2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
            out[n + i][n + j] = a[j][i]
    return out


def charge(n):
    out = zero(2 * n)
    for i in range(n):
        out[i][n + i] = F(1)
        out[n + i][i] = F(-1)
    return out


def pfaffian_polynomial(matrix):
    """Independent exact Pfaffian in Q[s,t]/(s²,t²)."""
    n = len(matrix)

    @lru_cache(None)
    def pf(indices):
        if not indices:
            return ONE
        first = indices[0]
        out = ZERO
        for position in range(1, len(indices)):
            second = indices[position]
            rest = indices[1:position] + indices[position + 1:]
            term = pmul(matrix[first][second], pf(rest))
            if position % 2 == 0:
                term = pneg(term)
            out = padd(out, term)
        return out

    value = pf(tuple(range(n)))
    return value, pf.cache_info().currsize


def hessian(m, ma, mb, mab):
    g = inverse(m)
    return -trace(sub(mul(g, mab), chain(g, mb, g, ma))) / 2


def fixture(seed):
    n = 6
    a = zero(n)
    da = zero(n)
    db = zero(n)
    dab = zero(n)
    ea = zero(n)
    eb = zero(n)
    eab = zero(n)
    e = scale(F(1, 80 + seed), eye(n))
    for i in range(n):
        a[i][i] = F(3) + F(i + seed, 16)
        da[i][i] = F((-1) ** i, i + 3)
        db[i][i] = F(i - 2, 13 + seed)
        dab[i][i] = F(i + 1, 31 + seed)
        ea[i][i] = F((-1) ** (i + seed), 47 + i)
        eb[i][i] = F(i + 1, 127 + seed)
        eab[i][i] = F((-1) ** i, 149 + seed)
        if i + 1 < n:
            a[i][i + 1] = a[i + 1][i] = F(1, 16)
            da[i][i + 1] = da[i + 1][i] = F(i + 1, 17)
            db[i][i + 1] = db[i + 1][i] = F(2 - i, 19)
            ea[i][i + 1] = ea[i + 1][i] = F(1, 97 + seed)
            eb[i][i + 1] = eb[i + 1][i] = F(-1, 101 + seed)
            eab[i][i + 1] = eab[i + 1][i] = F(1, 211 + seed)
    assert norm(sub(mul(da, db), mul(db, da))) > 0
    return tuple(lift(x) for x in (a, da, db, dab, e, ea, eb, eab))


def matrix_case(seed):
    m0, ma0, mb0, mab0, e, ea, eb, eab = fixture(seed)
    m, ma, mb, mab = (add(m0, e), add(ma0, ea),
                      add(mb0, eb), add(mab0, eab))
    g0, g = inverse(m0), inverse(m)
    dg = sub(g, g0)
    c = charge(6)
    jets = [mul(c, x) for x in (m, ma, mb, mab)]
    for a in jets:
        assert add(a, transpose(a)) == zero(12)
    matrix = [[tuple(a[i][j] for a in jets) for j in range(12)]
              for i in range(12)]
    p, count = pfaffian_polynomial(matrix)
    # log(Pf(s,t)) has st coefficient p11/p00-p10*p01/p00².
    exact_action_hessian = -(p[3] / p[0] - p[1] * p[2] / p[0] ** 2)
    actual = hessian(m, ma, mb, mab)
    reference = hessian(m0, ma0, mb0, mab0)
    assert exact_action_hessian == actual

    second_jet = add(mul(dg, mab0), mul(g, eab))
    terms = [chain(dg, mb0, g0, ma0),
             chain(g, mb0, dg, ma0),
             chain(g, eb, g, ma0),
             chain(g, mb0, g, ea),
             chain(g, eb, g, ea)]
    telescoped = zero(12)
    for term in terms:
        telescoped = add(telescoped, term)
    direct = sub(chain(g, mb, g, ma), chain(g0, mb0, g0, ma0))
    assert direct == telescoped
    assert actual - reference == -trace(sub(second_jet, telescoped)) / 2

    g0b, e0 = norm(g0), norm(e)
    q = g0b * e0
    assert 0 < q < 1
    gb, dgb = g0b / (1 - q), g0b * g0b * e0 / (1 - q)
    assert norm(g) <= gb and norm(dg) <= dgb
    ua, ub, uab = norm(ma0), norm(mb0), norm(mab0)
    eabn, ean, ebn = norm(eab), norm(ea), norm(eb)
    invoice = (dgb * uab + gb * eabn +
               dgb * (g0b + gb) * ua * ub +
               gb * gb * (ebn * ua + ub * ean + ebn * ean))
    assert abs(actual - reference) <= 6 * invoice

    # Omission controls: each intentionally wrong formula must disagree.
    wrong_majorana = 2 * actual
    wrong_without_seagull = trace(chain(g, mb, g, ma)) / 2
    wrong_without_double_error = -trace(
        sub(second_jet, sub(telescoped, terms[-1]))) / 2
    assert wrong_majorana != exact_action_hessian
    assert wrong_without_seagull != exact_action_hessian
    assert wrong_without_double_error != actual - reference
    return {
        "seed": seed, "dimension": 12, "pfaffian_subsets": count,
        "full_pfaffian_hessian": str(actual),
        "reference_hessian": str(reference),
        "comparison_error": str(abs(actual - reference)),
        "comparison_upper_bound": str(6 * invoice),
        "inverse_series_q": str(q),
        "noncommuting_jets": True,
        "five_product_telescoping": True,
        "all_three_omission_controls_rejected": True,
    }


def incidences(side):
    sites = list(product(range(side), repeat=4))
    counts = {x: 0 for x in sites}
    plaquettes = 0
    for x in sites:
        for mu, nu in combinations(range(4), 2):
            corners = []
            for sm, sn in product((0, 1), repeat=2):
                y = list(x)
                y[mu] = (y[mu] + sm) % side
                y[nu] = (y[nu] + sn) % side
                corners.append(tuple(y))
            assert len(set(corners)) == 4
            for y in corners:
                counts[y] += 1
            plaquettes += 1
    assert set(counts.values()) == {24}
    assert sum(counts.values()) == 4 * plaquettes
    factor = F(12, 2) * F(4, 24)
    assert factor == 1
    return {"side": side, "sites": len(sites), "plaquettes": plaquettes,
            "incidences_per_site": 24, "majorana_color_corner_factor": str(factor)}


def repeated_holonomy():
    # T_n(1)=1 and T_n'(1)=n² from the exact Chebyshev recurrence.
    previous, current = (F(1), F(0)), (F(1), F(1))
    rows = [{"n": 1, "second_price_response": "1"}]
    for n in range(2, 129):
        following = (2 * current[0] - previous[0],
                     2 * current[0] + 2 * current[1] - previous[1])
        assert following == (F(1), F(n * n))
        rows.append({"n": n, "second_price_response": str(following[1])})
        previous, current = current, following
    assert F(1, 54) / (F(9) ** 2) == F(1, 4374)
    return {"checked_n": [1, 128], "values": rows,
            "actual_wilson_hessian_lower_coefficient": "1/4374"}


def norm_budget_controls():
    # The full R2 polynomial vanishes exactly at zero perturbation.
    # Isolate the e1² term: it cannot be hidden in a linearized bound.
    g0 = g = F(1)
    dg = F(0)
    u1 = u2 = e0 = e2 = F(0)
    e1 = F(1, 7)
    invoice = dg * u2 + g * e2 + dg * (g0 + g) * u1 * u1 + \
        g * g * (2 * u1 * e1 + e1 * e1)
    assert invoice == F(1, 49)
    # Exact normalization coefficients in units log(L)/pi².
    gauge, majorana = F(-11, 3), F(2, 3)
    assert gauge + majorana == -3
    assert (gauge + majorana) / gauge == F(9, 11)
    return {"isolated_double_error_invoice": str(invoice),
            "gauge_shell_coefficient": str(gauge),
            "majorana_shell_coefficient": str(majorana),
            "sum_shell_coefficient": str(gauge + majorana),
            "reference_ratio": "9/11",
            "scope": "normalization algebra only; no lattice shell identification"}


def generate():
    return {
        "schema_version": 1,
        "task": "cliff40-06",
        "input_main": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "arithmetic": "exact fractions; no floating-point tests",
        "matrix_cases": [matrix_case(seed) for seed in (1, 2, 4, 7)],
        "plaquette_incidence_cases": [incidences(side) for side in (3, 4)],
        "holonomy": repeated_holonomy(),
        "budget_controls": norm_budget_controls(),
        "excluded_claims": [
            "No proof of actual generated interacting gauge-jet bounds.",
            "No proof of the blocked free lattice shell remainder.",
            "No closure of Issue140, C16 or the full October Rep.",
            "No Lean build or formal verification."
        ]
    }


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("determinant_curvature_certificate.json")
    payload = json.dumps(generate(), indent=2, sort_keys=True) + "\n"
    if args.write:
        path.write_text(payload, encoding="utf-8")
    else:
        assert path.read_text(encoding="utf-8") == payload, "certificate differs"
    print("PASS: 4 full 12-coordinate exact Pfaffian Hessians; "
          "5-term telescoping; 12 omission controls; 128 holonomy responses; "
          "2 complete plaquette-incidence tori.")


if __name__ == "__main__":
    main()
