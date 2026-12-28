#!/usr/bin/env python3
"""Rational certificate for the ramp budget at the original N=432 witness.

No floating-point value is used by an assertion. The only float conversion
is explicitly marked display-only output after all exact checks.
"""
from fractions import Fraction as F
from math import isqrt
import json


def complex_mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def atan_sum(x, count):
    return sum(((-1)**k*x**(2*k+1)/F(2*k+1)
                for k in range(count)), F())


def pi_bounds():
    # Exact tangent-addition certificate for Machin's identity.
    z = (F(1), F(0))
    for _ in range(4):
        z = complex_mul(z, (F(1), F(1, 5)))
    z = complex_mul(z, (F(1), -F(1, 239)))
    assert z[0] == z[1] > 0
    # 0 < 4 atan(1/5) - atan(1/239) < 4/5 < pi/2,
    # so its argument is pi/4, not a different tangent branch.
    assert 4*(F(1, 5)-F(1, 5)**3/3)-F(1, 239) > 0
    lo = 16*atan_sum(F(1, 5), 12)-4*atan_sum(F(1, 239), 7)
    hi = 16*atan_sum(F(1, 5), 13)-4*atan_sum(F(1, 239), 6)
    decimal_lo = F(3141592653589793, 10**15)
    decimal_hi = F(3141592653589794, 10**15)
    assert decimal_lo < lo < hi < decimal_hi
    return decimal_lo, decimal_hi


def exp_bounds(x, degree):
    assert x >= 0 and x < degree+2
    term, partial = F(1), F(1)
    for k in range(1, degree+1):
        term *= x/k
        partial += term
    first_omitted = term*x/(degree+1)
    # For every later term the consecutive ratio is <= x/(degree+2).
    tail = first_omitted/(1-x/(degree+2))
    return partial, partial+tail


def sqrt_bounds(x, decimal_places=22):
    assert x >= 0
    scale = 10**decimal_places
    root = isqrt(x.numerator*scale*scale//x.denominator)
    lo, hi = F(root, scale), F(root+1, scale)
    assert lo*lo <= x < hi*hi
    return lo, hi


def main():
    n = 432
    v = n**4
    t = F(9820671690445, 10**17)
    a, c0 = F(4, 7), F(49)
    u = t+c0/v
    assert 0 < t < F(1, 5184) < F(1, 2592)
    pair_cost = F(3, 4)*(F(3, 4)/a+1/c0)
    assert pair_cost == F(3135, 3136) < 1

    pi_lo, pi_hi = pi_bounds()
    exp15_lo, exp15_hi = exp_bounds(F(3, 2), 32)
    x_lo = pi_lo*u/(20*(1-a))
    x_hi = pi_hi*u/(20*(1-a))
    sqrt_lo = sqrt_bounds(x_lo)[0]
    sqrt_hi = sqrt_bounds(x_hi)[1]
    prefactor = F(24, 5)*n*u/(1-t)
    e_lo = prefactor*exp15_lo*(1+n*sqrt_lo)**3
    e_hi = prefactor*exp15_hi*(1+n*sqrt_hi)**3
    certificate_lo = F(422963138369, 10**10)
    certificate_hi = F(422963138370, 10**10)
    assert certificate_lo < e_lo <= e_hi < certificate_hi < F(423, 10)

    # Bound the actual positive comparison norm, not only its logarithm.
    exp423_hi = exp_bounds(F(423, 10), 180)[1]
    assert exp423_hi < F(25*10**17)
    assert 1/exp423_hi > F(4, 10**19)

    # The previously published coarse spatial-projection bound has
    # u_old=t+128/V and E_old=48e/(1-t)[N u_old+(128pi)^1.5 V u_old^2.5].
    old_u = t+F(128, v)
    exp1_lo, exp1_hi = exp_bounds(F(1), 32)
    old_x_lo, old_x_hi = 128*pi_lo*old_u, 128*pi_hi*old_u
    old_sqrt_lo = sqrt_bounds(old_x_lo)[0]
    old_sqrt_hi = sqrt_bounds(old_x_hi)[1]
    old_e_lo = (48*exp1_lo/(1-t)*
                (n*old_u+v*old_u*old_x_lo*old_sqrt_lo))
    old_e_hi = (48*exp1_hi/(1-t)*
                (n*old_u+v*old_u*old_x_hi*old_sqrt_hi))
    old_certificate_lo = F(3503058750, 1000)
    old_certificate_hi = F(3503058751, 1000)
    assert F(3503000) < old_certificate_lo < old_e_lo
    assert old_e_hi < old_certificate_hi

    print(json.dumps({
        "status": "PASS",
        "method": "exact rational arithmetic; Machin alternating series, positive Taylor remainder, integer sqrt",
        "physical_input": {
            "N": n, "V": v, "negative_mass_m": "-9820671690445/100000000000000000",
            "witness_source": "stage45_wilson_homogeneous_sign_20261128/verify_homogeneous_sign.py",
            "new_auxiliary_a": "4/7", "new_auxiliary_epsilon": "49/V",
            "same_radius_pair_cost": str(pair_cost),
        },
        "certified_intervals": {
            "pi": [str(pi_lo), str(pi_hi)],
            "new_E": [str(certificate_lo), str(certificate_hi)],
            "old_E": [str(old_certificate_lo), str(old_certificate_hi)],
        },
        "exact_consequences": {
            "new_E_less_than": "423/10",
            "old_E_greater_than": "3503000",
            "same_radius_source_ratio_less_than": "2500000000000000000",
            "average_sign_greater_than": "4/10000000000000000000",
            "Z_over_selected_Z_star_greater_than": "4/10000000000000000000",
        },
        "noncertificate_display_only": {
            "new_E_lower_endpoint": float(e_lo),
            "new_E_upper_endpoint": float(e_hi),
            "old_E_lower_endpoint": float(old_e_lo),
            "old_E_upper_endpoint": float(old_e_hi),
        },
        "scope": "finite original thermal measure at the same mass as the N432 sign witness; no numerical gauge integration and no thermodynamic claim",
    }, indent=2))


if __name__ == "__main__":
    main()
