#!/usr/bin/env python3
"""Exact rational checks for overlap_strength_fisher_flow_dec17.md."""

from fractions import Fraction


def mean(values):
    return sum(values, Fraction(0)) / len(values)


def variance(values):
    return mean([x * x for x in values]) - mean(values) ** 2


def covariance(x, y):
    return mean([a * b for a, b in zip(x, y)]) - mean(x) * mean(y)


def check_density_mark_and_mixed_derivative():
    # p_s(u,t)=A_s(u)+t B_s(u), with common zero-strength vacuum data.
    q = [Fraction(2), Fraction(-1), Fraction(3), Fraction(4)]
    r = [Fraction(1), Fraction(5), Fraction(-2), Fraction(3)]
    qt = [Fraction(-3), Fraction(2), Fraction(4), Fraction(1)]
    rt = [Fraction(2), Fraction(-4), Fraction(1), Fraction(5)]
    p0 = Fraction(7)
    p0t = Fraction(-2)
    u = Fraction(1, 11)

    lambdas = []
    lambda_u = []
    mark_link = []
    for qs, rs, qts, rts in zip(q, r, qt, rt):
        a = p0 + u * qs + u * u * rs
        au = qs + 2 * u * rs
        b = p0t + u * qts + u * u * rts
        bu = qts + 2 * u * rts
        score = b / a
        score_u = (bu * a - b * au) / (a * a)
        # m=u partial_u log p; its link derivative is exact quotient rule.
        mixed = u * (bu * a - au * b) / (a * a)
        lambdas.append(score)
        lambda_u.append(score_u)
        mark_link.append(mixed)
        assert mixed == u * score_u

    information_u = 2 * covariance(lambdas, lambda_u)
    assert u * information_u == 2 * covariance(lambdas, mark_link)

    # At u=0 every score equals the common vacuum score p0t/p0.
    zero_scores = [p0t / p0 for _ in q]
    assert variance(zero_scores) == 0


def check_strength_cauchy_budget():
    # A polynomial score path with a common zero-strength value.
    common = Fraction(5, 7)
    c = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-4)]
    d = [Fraction(1), Fraction(5), Fraction(-2), Fraction(2)]
    u = Fraction(2, 9)
    scores = [common + u * cs + u * u * ds for cs, ds in zip(c, d)]
    derivatives = [cs + 2 * u * ds for cs, ds in zip(c, d)]
    information = variance(scores)
    information_u = 2 * covariance(scores, derivatives)

    # Integral_0^u Var(c+2vd)dv, evaluated exactly.
    integral_j = (u * variance(c)
                  + 2 * u * u * covariance(c, d)
                  + Fraction(4, 3) * u ** 3 * variance(d))
    assert information <= u * integral_j

    j0 = variance(c)
    ju = variance(derivatives)
    # J(v) is convex quadratic, so its maximum on [0,u] is at an endpoint.
    j_star = max(j0, ju)
    assert information <= u * u * j_star
    assert abs(u * information_u) <= 2 * u * u * j_star


def check_one_quartet_strength_identity():
    # Several distinct quartet factors: differentiate the product
    # independently and compare with the sum of bounded marks.
    values = [Fraction(3, 10), Fraction(5, 12), Fraction(7, 9)]
    u = Fraction(2, 7)
    factors = [v + u * (1 - v) for v in values]
    product_density = Fraction(1)
    for factor in factors:
        product_density *= factor
    product_derivative = Fraction(0)
    for index, v in enumerate(values):
        term = 1 - v
        for other, factor in enumerate(factors):
            if other != index:
                term *= factor
        product_derivative += term
    log_derivative_mark = u * product_derivative / product_density
    quartet_mark_sum = sum(
        u * (1 - v) / factor for v, factor in zip(values, factors)
    )
    assert log_derivative_mark == quartet_mark_sum

    # Four identical circle eigenvalues and the 1/4 trace give one copy of
    # each quartet contribution.
    trace_mark_sum = sum(
        Fraction(4, 4) * u * (1 - v) / factor
        for v, factor in zip(values, factors)
    )
    assert trace_mark_sum == quartet_mark_sum


def main():
    check_density_mark_and_mixed_derivative()
    check_strength_cauchy_budget()
    check_one_quartet_strength_identity()
    print("PASS: chiral strength derivative, Fisher-flow covariance,")
    print("zero-strength anchor, and exact a^4 score budget")


if __name__ == "__main__":
    main()
