#!/usr/bin/env python3
"""Exact checks for overlap_origin_fisher_budget_dec17.md."""

from fractions import Fraction


def mean(values):
    return sum(values, Fraction(0)) / len(values)


def variance(values):
    return mean([x * x for x in values]) - mean(values) ** 2


def covariance(x, y):
    return mean([a * b for a, b in zip(x, y)]) - mean(x) * mean(y)


def fisher_gap(a, b):
    # p_s(t)=1+a_s t+b_s t^2.
    log_bar_second = 2 * mean(b) - mean(a) ** 2
    mean_log_second = mean([2 * b[i] - a[i] ** 2 for i in range(len(a))])
    return log_bar_second - mean_log_second


def check_fisher_identity_and_common_factor():
    a = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-2)]
    b = [Fraction(5), Fraction(-3), Fraction(7), Fraction(4)]
    gap = fisher_gap(a, b)
    assert gap == variance(a)
    assert gap >= 0

    # Multiply every p_s by g(t)=1+c t+d t^2.
    c = Fraction(7, 3)
    d = Fraction(-5, 4)
    a_new = [x + c for x in a]
    b_new = [b[i] + d + a[i] * c for i in range(len(a))]
    assert fisher_gap(a_new, b_new) == gap
    assert variance(a_new) == variance(a)


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def csub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1],
            x[0] * y[1] + x[1] * y[0])


def cconj(x):
    return (x[0], -x[1])


def cscale(q, x):
    return (q * x[0], q * x[1])


def real(x):
    return x[0]


def abs2(x):
    return real(cmul(cconj(x), x))


def circle(y):
    den = 1 + y * y
    return (Fraction(1, den), Fraction(-y, den))


def check_response_bounds():
    # One-coordinate circle-algebra diagnostic. The inequalities themselves
    # are dimension-independent and are applied to full physical traces.
    y = Fraction(1, 2)
    a0 = circle(y)
    one_minus = csub((Fraction(1), Fraction(0)), a0)
    assert (Fraction(1) - real(a0)) / 4 <= Fraction(1, 16)
    assert abs2(one_minus) <= Fraction(1, 4)

    velocities = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-2)]
    scores = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-2)]
    minus_i = (Fraction(0), Fraction(-1))
    derivatives = [cscale(u, cmul(minus_i, cmul(a0, a0)))
                   for u in velocities]
    mark_derivatives = [
        -real(cmul(cconj(one_minus), derivative)) / 2
        for derivative in derivatives
    ]
    response = mean([abs2(x) for x in derivatives])
    information = variance(scores)
    mark_variance = variance(mark_derivatives)
    cov = covariance(mark_derivatives, scores)
    assert mark_variance <= response / 16
    assert cov > 0
    assert 4 * cov * cov <= response * information / 4

    # Young's inequality for several exact positive eta values.
    for eta in [Fraction(1, 3), Fraction(1), Fraction(7, 2)]:
        right = eta * response / 4 + information / (4 * eta)
        assert right * right >= response * information / 4


def check_sign_free_acceleration_bound():
    # Exact complex vectors representing average A_s''-B'' and 1-B.
    one_minus_b = [(Fraction(1, 5), Fraction(1, 10)),
                   (Fraction(-1, 10), Fraction(1, 5))]
    acceleration = [(Fraction(3, 7), Fraction(-2, 9)),
                    (Fraction(5, 11), Fraction(1, 13))]
    norm_b = sum(abs2(x) for x in one_minus_b)
    assert norm_b <= Fraction(1, 4)
    pairing = sum(real(cmul(cconj(x), y))
                  for x, y in zip(one_minus_b, acceleration))
    norm_a = sum(abs2(x) for x in acceleration)
    # |-(1/2)<1-B,C>| <= (1/4)||C||.
    assert (pairing / 2) ** 2 <= norm_a / 16


def main():
    check_fisher_identity_and_common_factor()
    check_response_bounds()
    check_sign_free_acceleration_bound()
    print("PASS: relative-origin Fisher curvature, common-factor invariance,")
    print("circle-response covariance, Young, and acceleration bounds")


if __name__ == "__main__":
    main()
