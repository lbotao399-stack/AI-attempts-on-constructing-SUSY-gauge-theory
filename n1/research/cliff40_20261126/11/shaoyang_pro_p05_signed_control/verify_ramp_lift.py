#!/usr/bin/env python3
"""Exact CPU controls for ramp_lift.md; Python standard library only.

The Green certificate is finite residue checking attached to an analytic
all-N tail. Small matrix controls are not Wilson gauge-ensemble samples.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
import math


def mm(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F())
             for j in range(len(b[0]))] for i in range(len(a))]


def tr(a):
    return [list(x) for x in zip(*a)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def det2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def psd2(a):
    return a == tr(a) and a[0][0] >= 0 and a[1][1] >= 0 and det2(a) >= 0


def inv2(a):
    d = det2(a)
    assert d
    return [[a[1][1] / d, -a[0][1] / d],
            [-a[1][0] / d, a[0][0] / d]]


def kron(a, b):
    return [[a[i][j] * b[u][v]
             for j in range(len(a[0])) for v in range(len(b[0]))]
            for i in range(len(a)) for u in range(len(b))]


def minor(a, indexes):
    return [[a[i][j] for j in indexes] for i in indexes]


def pf(a):
    n = len(a)
    if not n:
        return F(1)
    assert n % 2 == 0
    return sum(((-1) ** (j + 1) * a[0][j] *
                pf(minor(a, [k for k in range(1, n) if k != j]))
                for j in range(1, n)), F())


def product_of(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def green_checks():
    records = []
    for n in range(3, 50):
        squares = Counter(min(j, n - j) ** 2 for j in range(n))
        counts = Counter({0: 1})
        for _ in range(4):
            nxt = Counter()
            for a, ca in counts.items():
                for b, cb in squares.items():
                    nxt[a + b] += ca * cb
            counts = nxt
        assert sum(counts.values()) == n ** 4 and counts[0] == 1
        exact = sum((F(c, s) for s, c in counts.items() if s), F()) / (8*n*n)
        assert exact <= F(3, 4)
        records.append((n, exact))
    # The trigonometric constants use pi < 22/7, then square positives.
    assert F(22, 28) < F(4, 5)
    assert F(22, 21) ** 2 < 2 * F(3, 4) ** 2
    assert F(22, 21) ** 2 < 3 * F(61, 100) ** 2
    h = 25
    harmonic = sum((F(1, j) for j in range(1, h+1)), F())
    tail = (F(61, 100)*(1+F(1, h)) + F(9, 4*h)
            + F(6, 5)*harmonic/(h*h) + F(1, 2*h*h))
    assert tail < F(3, 4)
    # Analytic monotonicity uses H_H >= 1 and the positive polynomial
    # (2H+1)(H+1)-H^2 = H^2+3H+1, for every positive integer H.
    worst_n, worst = max(records, key=lambda r: r[1])
    return {
        "finite_periods": len(records),
        "period_interval": [3, 49],
        "max_rational_sine_bound_period": worst_n,
        "max_rational_sine_bound_decimal_display_only": float(worst),
        "tail_threshold_H": h,
        "tail_rational": str(tail),
        "tail_decimal_display_only": float(tail),
        "analytic_tail_covers": "all N >= 50",
        "claimed_exact_bound": "3/4",
    }


def ramp_checks():
    scalar_count = 0
    for t in [F(0), F(1, 8192), F(1, 2592)]:
        for eps in [F(8, 3**4), F(8, 12**4), F(8, 432**4)]:
            u = t+eps
            for w in [F(0), u, 2*u, 3*u, 4*u, F(7)]:
                b = 2*max(F(0), u-w/3)
                h = w-t+b
                assert h >= F(2, 3)*w+eps
                assert 2*h-b >= F(4, 3)*w+2*eps
                scalar_count += 1
    source_diagonal = F(3, 2)*F(3, 4)+F(1, 8)
    pair_weight = 3*source_diagonal/4
    assert source_diagonal == F(5, 4)
    assert pair_weight == F(15, 16) < 1
    optimized_pairs = [(F(4, 7), 49, F(3135, 3136)),
                       (F(3, 5), 13, F(207, 208))]
    for a, c0, expected in optimized_pairs:
        actual = F(3, 4)*(F(3, 4)/a+F(1, c0))
        assert actual == expected < 1
    invalid_budget = F(3, 4)*(F(3, 4)/F(1, 2)+F(1, 8))
    assert invalid_budget == F(39, 32) > 1

    # Actual noncommutation is present between the two positive toy forms.
    q = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    assert mm(tr(q), q) == ident(2)
    matrix_count = 0
    for t in [F(0), F(1, 8192), F(1, 2592)]:
        eps = F(8, 12**4)
        u = t+eps
        for ws in [[F(0), 6*u], [u, 2*u], [3*u, 5*u]]:
            diag = [[ws[0], F(0)], [F(0), ws[1]]]
            bs = [2*max(F(0), u-w/3) for w in ws]
            bdiag = [[bs[0], F(0)], [F(0), bs[1]]]
            wsp = mm(mm(q, diag), tr(q))
            b = mm(mm(q, bdiag), tr(q))
            wtm = [[u, F(0)], [F(0), 2*u]]
            assert mm(wsp, wtm) != mm(wtm, wsp)
            w = add(wsp, wtm)
            h = add(add(w, scale(-t, ident(2))), b)
            assert psd2(add(h, scale(-1, add(scale(F(2, 3), w),
                                            scale(eps, ident(2))))))
            assert psd2(add(scale(2, h), scale(-1, b)))
            assert det2(h) > 0
            matrix_count += 1
    return {"scalar_ramp_checks": scalar_count,
            "noncommuting_matrix_checks": matrix_count,
            "canonical_source_diagonal_bound": str(source_diagonal),
            "same_radius_pair_weight": str(pair_weight),
            "two_optimized_source_budgets": "3135/3136, 207/208",
            "rejected_radius_budget_negative_control": str(invalid_budget)}


def fock_checks():
    count = 0
    t, eps = F(1, 2592), F(8, 12**4)
    u = t+eps
    ws = [F(0), u/3, u, 2*u, 3*u, 4*u, 6*u, F(6)]
    factors = [1+2*max(F(0), u-w/3)/(1-t+w) for w in ws]
    maximum = product_of(factors)
    for bits in product([0, 1], repeat=len(ws)):
        ratio = product_of(f for f, hole in zip(factors, bits) if hole)
        assert 1 <= ratio <= maximum
        count += 1
    assert maximum == product_of(factors)
    return {"complete_occupation_subsets": count,
            "largest_ratio_is_all_unoccupied": True}


def cofactor_checks():
    # These 4-coordinate controls check the inherited all-degree bound.
    # They are deliberately NOT described as original Wilson backgrounds.
    j = [[F(0), F(1)], [F(-1), F(0)]]
    charge = kron(ident(2), j)
    t, eps = F(1, 4096), F(1, 8192)
    u = t+eps
    cases = [
        ("negative", [F(0), 2*t], [[F(0), F(0)], [F(0), F(0)]]),
        ("zero", [t, 2*t], [[F(0), F(0)], [F(0), F(0)]]),
        ("noncommuting", [F(0), 2*t], [[t/8, t/8], [t/8, t/8]]),
    ]
    count, signs = 0, {}
    for name, ws, wt in cases:
        wsp = [[ws[0], F(0)], [F(0), ws[1]]]
        bdiag = [[2*max(F(0), u-ws[0]/3), F(0)],
                 [F(0), 2*max(F(0), u-ws[1]/3)]]
        d = add(add(wsp, wt), scale(-t, ident(2)))
        h = add(d, bdiag)
        assert psd2(h) and det2(h) > 0
        ah = mm(charge, kron(h, ident(2)))
        a = mm(charge, kron(d, ident(2)))
        assert a == scale(-1, tr(a))
        assert ah == scale(-1, tr(ah))
        pstar, body = pf(ah), pf(a)
        assert pstar > 0
        signs[name] = (body > 0)-(body < 0)
        hi = kron(inv2(h), ident(2))
        for k in range(3):
            for inserted in combinations(range(4), 2*k):
                complementary = [i for i in range(4) if i not in inserted]
                coef = pf(minor(a, complementary))
                rhs_squared = pstar*pstar*(9**k)*product_of(hi[i][i] for i in inserted)
                assert coef*coef <= rhs_squared
                if k == 2:
                    assert coef == 1  # Full saturation, even when body=0.
                count += 1
    assert signs == {"negative": -1, "zero": 0, "noncommuting": -1}
    # A wrong proof dropping saturation would assign zero to every source
    # on the zero-body case, contradicting the exact final check above.
    return {"all_degree_cofactor_checks": count,
            "body_signs": signs,
            "zero_body_saturation": "exactly 1",
            "scope": "algebraic controls, not Wilson gauge samples"}


def pressure_display():
    old_bulk = 48*math.e*(128*math.pi)**1.5
    new_expanded_bulk = 96*math.exp(1.5)/5*(3*math.pi/20)**1.5
    return {"noncertificate_float_display": True,
            "old_expanded_bulk_coefficient_without_1_over_1_minus_t": old_bulk,
            "new_expanded_bulk_coefficient_without_1_over_1_minus_t": new_expanded_bulk,
            "coefficient_ratio": old_bulk/new_expanded_bulk,
            "remaining_volume_power": "V*t^(5/2)"}


if __name__ == "__main__":
    print(json.dumps({"status": "PASS", "exact_green": green_checks(),
                      "ramp": ramp_checks(), "fock": fock_checks(),
                      "cofactors": cofactor_checks(),
                      "display": pressure_display()}, indent=2))
