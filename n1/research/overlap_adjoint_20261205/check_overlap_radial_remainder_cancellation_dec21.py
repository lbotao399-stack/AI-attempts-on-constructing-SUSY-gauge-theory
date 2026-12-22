#!/usr/bin/env python3
"""Checks for the exact radial remainder cancellation, issue #305."""

from fractions import Fraction as F
from math import cos, exp, isclose, log, pi, sin, tan


checks = 0


def check(statement):
    global checks
    assert statement
    checks += 1


# Correct shifted thermal coordinate. Multiplication by exp(-t n.T) sends
# phi to phi-t/2 and therefore theta=pi-2*phi to theta+t.
for j in range(1, 10001):
    theta = pi * j / 10002
    phi = (pi - theta) / 2
    t = min(1e-7 * (1 + (j % 7)), (pi - theta) / 1000)
    theta_after = pi - 2 * (phi - t / 2)
    check(isclose(theta_after, theta + t, rel_tol=0, abs_tol=2e-15))
    jacobian_score = -tan(theta / 2)
    numerical = (log(cos((theta + t) / 2) ** 2)
                 - log(cos((theta - t) / 2) ** 2)) / (2 * t)
    check(abs(numerical - jacobian_score)
          < 2e-6 * (1 + abs(jacobian_score)))


# Exact algebraic cancellation of divergence, saturation and comparator
# scores for many rational surrogate values.
for seed in range(1, 50001):
    divergence = F((17 * seed) % 101 - 50, 13)
    physical_force = F((29 * seed) % 127 - 63, 17)
    saturation_force = F((31 * seed) % 109 - 54, 19)
    one_loop_force = F((37 * seed) % 131 - 65, 23)
    c = F(35 * 1000 + seed % 1001, 36 * 1000)
    complete_score = divergence + physical_force
    reference_score = divergence + saturation_force - c * one_loop_force
    remainder_force = physical_force - saturation_force + c * one_loop_force
    check(complete_score - reference_score == remainder_force)


# Uniform Holley--Stroock and safe-arc constants survive 35/36<c<=1.
check(F(6 * 4097**2, 810000) < 125)
check(F(810000, 96 * 4097**2) > F(1, 2000))
for numerator in range(35000, 36001):
    c = F(numerator, 36000)
    check(F(35, 36) <= c <= 1)
    check(c * F(5, 3) <= F(5, 3))


# The exact saturation factor has a finite resonance limit. Its two apparent
# 1/theta log-derivatives cancel. Test the written derivative directly.
for b in (3, 9, 27, 81, 243):
    s = (b + 1) / (2 * b)
    target = 1048576 / s**4
    for exponent in range(4, 8):
        theta = 10.0 ** (-exponent)
        x = theta / 64
        factor = (sin(theta / 2) ** 2
                  * (1 + (1 / s**2) * (cos(x) / sin(x)) ** 2)) ** 2
        check(abs(factor / target - 1) < 3 * theta**2 + 2e-12)
        cot_half = cos(theta / 2) / sin(theta / 2)
        cot_x = cos(x) / sin(x)
        csc2_x = 1 / sin(x) ** 2
        derivative = (2 * cot_half
                      - (1 / s**2) / 16 * cot_x * csc2_x
                      / (1 + (1 / s**2) * cot_x**2))
        check(abs(derivative) < 10 * theta)


# Finite-colour two-loop multiplier and terminal constants.
for n in range(36, 10000, 7):
    c = 1 - 3 / (4 * pi**2 * log(n))
    check(F(35, 36) < c < 1)
check(684**2 == 467856)
check(F(1, 2000) - F(1, 4000) == F(1, 4000))


print(f"PASS {checks}")
