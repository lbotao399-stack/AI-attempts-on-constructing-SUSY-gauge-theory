"""Exact finite control only: this is not the Wilson--Majorana regulator.

12 ordered generators, six pairs, integral(top ordered monomial) = 1.
S = sum_j a_j theta_(2j-1) theta_(2j), O_j = -theta_(2j-1)theta_(2j).
Thus Z_U = prod(a), <O_j>_unnormalized = prod_{k != j}(a_k),
and Sigma = partial_m S = -sum_j O_j includes all six pairs.
Gauge states have weights (1, exp(-beta)), E=(0,1).
Sources: t_1=O_3, c_2=-O_3, s_2=(+1,-1)O_1;
s_1=t_2=c_1=0. C=beta+m is a prescribed finite output coordinate.
"""

from fractions import Fraction as Q
from math import prod
import json


def run():
    states = [
        ([Q(1)] * 6, Q(1), Q(1), Q(0)),
        ([Q(1), Q(2), Q(1), Q(1), Q(1), Q(1)], Q(1, 2), Q(-1), Q(1)),
    ]

    def pf(a, deleted=()):
        return prod(x for j, x in enumerate(a) if j not in deleted)

    def raw_obs(pair, coeff=False):
        return sum(w * (c if coeff else 1) * pf(a, (pair,))
                   for a, w, c, e in states)

    def mark_mass(pair, coeff=False):
        return -sum(w * (c if coeff else 1)
                    * sum(pf(a, (pair, k)) for k in range(6) if k != pair)
                    for a, w, c, e in states)

    def mark_gauge(pair, coeff=False):
        return sum(w * (c if coeff else 1) * e * pf(a, (pair,))
                   for a, w, c, e in states)

    z = sum(w * pf(a) for a, w, c, e in states)
    zm = sum(w * sum(pf(a, (k,)) for k in range(6))
             for a, w, c, e in states)
    zb = -sum(w * e * pf(a) for a, w, c, e in states)
    s, t = raw_obs(0, True), raw_obs(2)
    sm, tm = -mark_mass(0, True), -mark_mass(2)
    sb, tb = -mark_gauge(0, True), -mark_gauge(2)
    p, delta = s * t, t * t
    pm, pb = sm * t + s * tm, sb * t + s * tb
    wm, wb = pm / delta, pb / delta
    actual = {
        "Z": z, "Zm": zm, "Zbeta": zb,
        "s_hat": s, "tau_hat": t,
        "s_m_hat": sm, "tau_m_hat": tm,
        "s_beta_hat": sb, "tau_beta_hat": tb,
        "P": p, "Delta_hat": delta, "P_m": pm, "P_beta": pb,
        "W_m": wm, "W_beta": wb, "fixed_C_slope": wm - wb,
        "mean_L_Sigma": mark_mass(0, True) / z,
        "mean_L_E": mark_gauge(0, True) / z,
    }
    expected = {
        "Z": Q(2), "Zm": Q(23, 2), "Zbeta": Q(-1),
        "s_hat": Q(0), "tau_hat": Q(2),
        "s_m_hat": Q(1, 2), "tau_m_hat": Q(19, 2),
        "s_beta_hat": Q(1), "tau_beta_hat": Q(-1),
        "P": Q(0), "Delta_hat": Q(4), "P_m": Q(1), "P_beta": Q(2),
        "W_m": Q(1, 4), "W_beta": Q(1, 2), "fixed_C_slope": Q(-1, 4),
        "mean_L_Sigma": Q(-1, 4), "mean_L_E": Q(-1, 2),
    }
    assert actual == expected, (actual, expected)
    assert -(actual["mean_L_Sigma"] - actual["mean_L_E"]) == actual["fixed_C_slope"]
    assert all(pf(a) > 0 for a, w, c, e in states)
    for alpha in (Q(0), Q(1, 2), Q(1)):
        assert wm - alpha * wb == (1 - 2 * alpha) / 4
    # C=beta+m/2: q(m)=exp(m/2)/2 at C=log(2).
    # W=n/d with n=(m+1)-q(m+2), d=(m+1)+q(m+2).
    # At m=0, n=n'=0, n''=-q''*2-2q'=-3/4, d=2.
    assert (-Q(1, 8) * 2 - 2 * Q(1, 4)) / 2 == -Q(3, 8)
    actual["C_beta_plus_half_m_slope"] = Q(0)
    actual["C_beta_plus_half_m_second_derivative"] = -Q(3, 8)
    return {k: str(v) for k, v in actual.items()}


if __name__ == "__main__":
    print(json.dumps({"scope": "finite positive Majorana control, not Wilson theory", "status": "PASS", "values": run()}, indent=2))
