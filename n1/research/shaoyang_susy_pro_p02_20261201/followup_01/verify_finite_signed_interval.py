#!/usr/bin/env python3
"""Exact finite outer interval for the full FU01 anchor; no physical sign."""
from fractions import Fraction as F
from math import comb
import json


def certificate():
    n = 600006
    d = n // 3 - 4
    q = F(2592, 2593)
    # Reuse, without improving, the locked #261 kernel envelope.
    binomial_lower = sum((F(comb(2593, j), 2592**j)
                          for j in range(5)), F(0))
    assert binomial_lower > F(100, 37)
    blocks = 154
    assert 2*d >= blocks*2593
    r_upper = (20737**2 * (64 + 1444*F(22, 7)**2*n**6)
               * 2592**2 * F(37, 100)**blocks)
    r0 = F(1, 10**12)
    assert r_upper < r0
    # Both terms in (64+c*N^6) q^(2N/3-8) decrease for admitted N>=n.
    assert F(n+3, n)**3 * q < 1
    assert F(3, 2)**2 > 2

    radius = (1+r0)**2
    ep_upper = F(3, 2)*(2*r0+r0*r0)
    ed_upper = 2*(2*r0+r0*r0)
    assert -radius < 0 < radius
    assert -2*radius < 0 < 2*radius
    assert ep_upper > 0 and ed_upper > 0
    # A small nonzero error and a zero-containing interval cannot sign p*.
    assert not (-radius > ep_upper)
    assert not (radius < -ep_upper)
    # Wrong normalization would compare unlike physical quantities.
    assert 4608*2 == 9216
    assert 2*48**2 == 4608
    assert 2*96*48 == 9216
    slope = F(5185, 2*2592*2593)
    q_for_p = 2*ep_upper/(F(91, 200)*slope*slope)
    q_for_delta = 2*ed_upper/(F(13, 30)*slope)
    assert q_for_p > q_for_delta > 0

    return {
        "certificate_kind": "strict analytic full-measure outer interval",
        "physical_witness": {
            "base_pr261": "426a847ae2adc11a07d7c83394b946b4ebd47243",
            "mass": "1/2592",
            "beta": "4 log N",
            "time": "N/3",
            "N_min": n,
            "N_divisor": 3,
            "law": "original normalized oriented Wilson-Majorana",
            "sources": "complete original E+B; full spinor; both histories",
            "exterior": "actual original exterior marginal"
        },
        "common_scale": "Lambda_N=4608*N^3*kappa^2; not physical c2^2",
        "p_star_over_scale_open_interval": [str(-radius), str(radius)],
        "delta_star_over_scale_open_interval": [str(-2*radius), str(2*radius)],
        "unchanged_E_P_over_scale_strict_upper": str(ep_upper),
        "unchanged_E_D_over_scale_strict_upper": str(ed_upper),
        "old_kernel_bound_reused_without_improvement": True,
        "conditional_current_product_thresholds": {
            "actual_quantity": "Q=(a_plus*a_minus)/Lambda_N",
            "sufficient_Q_lower_for_p_star_gt_E_P": str(q_for_p),
            "sufficient_Q_lower_for_delta_star_gt_E_D": str(q_for_delta),
            "additional_unproved_inputs": ["G_plus,G_minus positive definite", "A_minus>=4*B_minus", "16*A_plus<=B_plus", "eta<=sinh(mu)/20"],
            "actual_current_product_lower_bound_supplied": False
        },
        "physical_frequency_onset": None,
        "polarization_hypothesis_verified": False,
        "intervals_contain_zero": True,
        "original_gauge_integrals_evaluated": 0,
        "endpoint_signs_certified": 0,
        "verdict": "NO_SIGN_FROM_THIS_INTERVAL"
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2, sort_keys=True))
