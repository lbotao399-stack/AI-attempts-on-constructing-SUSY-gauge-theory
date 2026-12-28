"""Exact finite extension of the inherited N=432 negative-Pfaffian certificate.

No ensemble sampling and no thermodynamic claim. Python standard library only.
"""
from contextlib import redirect_stdout
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import io
import json
import runpy

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / "coordination/project.json").is_file())
SOURCE = ROOT / "n1/research/stage45_wilson_homogeneous_sign_20261128/verify_homogeneous_sign.py"
SOURCE_SHA256 = "6ac80f284c6ebdc19900d61b69e21ca700dffe27dc99be41c41db49730255119"


def exact_floor(x, digits=18):
    base = 10 ** digits
    return str(F((x * base).numerator // (x * base).denominator, base))


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def main():
    source_hash = sha256(SOURCE.read_bytes()).hexdigest()
    assert source_hash == SOURCE_SHA256, "Changed scientific input"
    d = runpy.run_path(str(SOURCE))
    capture = io.StringIO()
    with redirect_stdout(capture):
        d["main"]()
    original = capture.getvalue()
    assert "34 exact Hermitian inertia checks" in original
    assert "Full oriented Wilson adjoint Majorana Pfaffian: negative" in original

    nside, t0 = d["N"], d["T"]
    qs = [d["quat"](v) for v in d["DATA"]]
    outside = min((F(24, nside) - 2 * sum(abs(x) for x in q[1:]))**2 / 2 - t0
                  for q in qs)
    phases = {j: d["trig"](j) for j in range(-11, 12)}
    lower = [{j: d["wilson_cost_lower"](q, cs) for j, cs in phases.items()}
             for q in qs]
    discarded = []
    retained = []
    for js in product(range(1, 12, 2), range(-10, 11, 2),
                      range(-10, 11, 2), range(-10, 11, 2)):
        margin = sum(lower[mu][j] for mu, j in enumerate(js)) - t0
        (discarded if margin > 0 else retained).append((margin, js))
    inside, argmin = min(discarded)
    assert len(discarded) == 7952 and len(retained) == 34
    spectral_shift = F(1, 10**13)
    assert outside > spectral_shift and inside > spectral_shift
    gamma = F(9, 10**14)
    assert spectral_shift - 12 * d["TRIG_ERROR"] > gamma

    epsilon, half_width = gamma / 32, gamma / 4
    assert 8 * epsilon + half_width == gamma / 2
    assert 0 < t0 - half_width < t0 + half_width < F(1, 5184)
    assert epsilon < 1 and F(22, 7)**3 < 32
    eta = F(3, 20000)
    volume = nside**4
    pair_count, links = 6 * volume, 4 * volume
    action_coefficient = 3 * volume * (eta + 4 * epsilon)**2
    amplitude_ratio = gamma / (2 * (8 - (t0 - half_width)))
    haar_per_link = epsilon**3 / 12
    assert 0 < amplitude_ratio < F(1, 2)
    assert 0 < haar_per_link < F(1, 2)
    # At beta>=0 the analytic lower bound is below 1/2; no huge rational
    # exponentiation or rounded probability is used in the certificate.
    assert pair_count > 1 and links > 1
    with localcontext() as ctx:
        ctx.prec = 50
        log_at_beta0 = pair_count * dec(amplitude_ratio).ln() + links * dec(haar_per_link).ln()
        beta_coefficient = dec(action_coefficient)
        size = {
            "log_lower_q_at_beta0_decimal_not_certificate": str(log_at_beta0),
            "coefficient_of_minus_beta_decimal_not_certificate": str(beta_coefficient),
        }

    report = {
        "scope": "Original N=432 finite thermal Wilson regulator, normalized Haar, all beta>=0",
        "source_sha256": source_hash,
        "inherited_exact_inertia_checks": 34,
        "discarded_inside_blocks": len(discarded),
        "discarded_inside_gap_rational_floor": exact_floor(inside),
        "discarded_inside_argmin": list(argmin),
        "outside_box_gap_rational_floor": exact_floor(outside),
        "global_singular_gap_lower": str(gamma),
        "fundamental_link_radius": str(epsilon),
        "mass_center": str(t0),
        "mass_half_width": str(half_width),
        "volume": volume,
        "majorana_coordinates": 12 * volume,
        "pfaffian_pairs": pair_count,
        "links": links,
        "negative_probability_lower_formula": "exp(-beta*action_coefficient)*amplitude_ratio^pfaffian_pairs*haar_per_link^links",
        "action_coefficient": str(action_coefficient),
        "amplitude_ratio": str(amplitude_ratio),
        "haar_per_link": str(haar_per_link),
        "size_only": size,
        "checks": "PASS",
        "excluded": "No upper negative-sector bound; no thermodynamic or tuned-root inference",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
