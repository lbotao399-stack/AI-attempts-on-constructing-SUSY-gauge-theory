#!/usr/bin/env python3
"""Exact rational checks for overlap_origin_hessian_dec17.md."""

from fractions import Fraction


def mean(values):
    return sum(values, Fraction(0)) / len(values)


def covariance(x, y):
    return mean([a * b for a, b in zip(x, y)]) - mean(x) * mean(y)


def quotient_second(n0, n1, n2, d0, d1, d2):
    return (n2 / d0 - n0 * d2 / (d0 * d0)
            - 2 * d1 * n1 / (d0 * d0)
            + 2 * n0 * d1 * d1 / (d0 * d0 * d0))


def check_weighted_hessian():
    # p_s(t)=1+a_s t+b_s t^2.  The b_s are deliberately nonconstant:
    # their complete cancellation from the flat-point Hessian is tested.
    a = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-2)]
    b = [Fraction(5), Fraction(-3), Fraction(7), Fraction(4)]

    # General first derivative: E_w[F']+Cov_w(F,lambda).
    f0 = [Fraction(1), Fraction(4), Fraction(-2), Fraction(3)]
    f1 = [Fraction(5), Fraction(-1), Fraction(6), Fraction(2)]
    first_direct = ((sum(a[i] * f0[i] + f1[i] for i in range(len(a)))
                     * len(a) - sum(f0) * sum(a))
                    / (len(a) * len(a)))
    first_formula = mean(f1) + covariance(f0, a)
    assert first_direct == first_formula

    m0 = Fraction(3, 20)
    m1 = [Fraction(4), Fraction(-2), Fraction(1), Fraction(5)]
    m2 = [Fraction(7), Fraction(3), Fraction(-4), Fraction(6)]
    comparator_second = Fraction(5, 2)

    d0 = Fraction(len(a))
    d1 = sum(a)
    d2 = 2 * sum(b)
    n0 = len(a) * m0
    n1 = sum(a[i] * m0 + m1[i] for i in range(len(a)))
    n2 = sum(2 * b[i] * m0 + 2 * a[i] * m1[i] + m2[i]
             for i in range(len(a)))
    direct = quotient_second(n0, n1, n2, d0, d1, d2) - comparator_second
    formula = mean(m2) - comparator_second + 2 * covariance(m1, a)
    assert direct == formula

    # Changing every density second derivative leaves the Hessian unchanged.
    b_shifted = [x + 11 * (i + 1) for i, x in enumerate(b)]
    d2_shifted = 2 * sum(b_shifted)
    n2_shifted = sum(2 * b_shifted[i] * m0 + 2 * a[i] * m1[i] + m2[i]
                     for i in range(len(a)))
    shifted = quotient_second(
        n0, n1, n2_shifted, d0, d1, d2_shifted) - comparator_second
    assert shifted == direct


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


def check_circle_derivatives():
    # A(t)=(1+i y(t))^-1, y'(0)=u, y''(0)=v.
    y = Fraction(2, 3)
    u = Fraction(-5, 4)
    v = Fraction(7, 6)
    a = circle(y)
    minus_i = (Fraction(0), Fraction(-1))
    a1 = cscale(u, cmul(minus_i, cmul(a, a)))
    a2 = cadd(
        cscale(v, cmul(minus_i, cmul(a, a))),
        cscale(-2 * u * u, cmul(cmul(a, a), a)),
    )
    one_minus_a = csub((Fraction(1), Fraction(0)), a)
    mark1_matrix = -real(cmul(cconj(one_minus_a), a1)) / 2
    mark2_matrix = (abs2(a1)
                    - real(cmul(cconj(one_minus_a), a2))) / 2

    mark1_scalar = y * u / (2 * (1 + y * y) ** 2)
    mark2_scalar = (y * v / (2 * (1 + y * y) ** 2)
                    + u * u * (1 - 3 * y * y)
                    / (2 * (1 + y * y) ** 3))
    assert mark1_matrix == mark1_scalar
    assert mark2_matrix == mark2_scalar


def check_integral_remainder_coefficient():
    # z(t)=q2*t^2/2+q3*t^3/6+q4*t^4/24.
    q2 = Fraction(7, 3)
    q3 = Fraction(-5, 2)
    q4 = Fraction(11, 4)
    for t in [Fraction(2, 5), Fraction(-3, 7)]:
        z = q2 * t * t / 2 + q3 * t ** 3 / 6 + q4 * t ** 4 / 24
        # z'''(r)=q3+q4*r; the oriented integral is valid for either sign.
        remainder = q3 * t ** 3 / 6 + q4 * t ** 4 / 24
        assert z - q2 * t * t / 2 == remainder
        k3 = max(abs(q3), abs(q3 + q4 * t))
        assert abs(remainder) <= k3 * abs(t) ** 3 / 6


def main():
    check_weighted_hessian()
    check_circle_derivatives()
    check_integral_remainder_coefficient()
    print("PASS: physical-weight Hessian, density-second-derivative cancellation,")
    print("terminal-circle derivatives, and exact cubic remainder coefficient")


if __name__ == "__main__":
    main()
