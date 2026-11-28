#!/usr/bin/env python3
"""Exact algebra checks for the complete-reference spatial-zero floor.

These checks do not evaluate the physical Haar integral or certify a
positive-coupling comparison. The imported analytic pair inequality is
separately identified in the proof and immutable source registry.
"""

from fractions import Fraction
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as s


ROOT = Path(__file__).resolve().parent


def check_zero(value):
    assert s.cancel(s.expand(value)) == 0


def main():
    checks = []
    registry = json.loads((ROOT / "source_registry.json").read_text())
    source = registry["sources"][0]
    raw = (ROOT / source["local_path"]).read_bytes()
    assert len(raw) == source["byte_length"]
    assert sha256(raw).hexdigest() == source["sha256"]
    assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == source["git_blob_sha"]

    Ei, Ej, Bi, Bj, ai, aj, ri, rj = s.symbols("Ei Ej Bi Bj ai aj ri rj")
    xi, yi, zi, Dxj, Dyj, Dzj = s.symbols("xi yi zi Dxj Dyj Dzj")
    original = ((Ei + Bi) * xi + 2 * Bi * ri * yi) * (Ej * Dxj + Bj * rj * Dyj)
    original -= (Ei - Bi) * ai * zi * Ej * aj * Dzj
    baseline = Ei * Ej * (xi * Dxj - zi * Dzj)
    remainder = Bi * Ej * xi * Dxj + (Ei + Bi) * Bj * rj * xi * Dyj
    remainder += 2 * Bi * ri * Ej * yi * Dxj + 2 * Bi * ri * Bj * rj * yi * Dyj
    remainder += Ej * (Ei - (Ei - Bi) * ai * aj) * zi * Dzj
    check_zero(original - baseline - remainder)
    checks.append({"name": "complete_double_sum_remainder", "scope": "Exact arbitrary two-label summand identity, with every term in both original products retained."})

    check_zero(Ei - (Ei - Bi) * ai * aj - Bi - (Ei - Bi) * (1 - ai * aj))
    checks.append({"name": "signed_coefficient_nonnegativity_factor", "scope": "Exact residual factorization. Positivity uses imported Ei>=Bi>=0 and abs(ai),abs(aj)<=1, not sign agreement of the mass factors."})

    x, p, q, den = s.symbols("x p q den", nonzero=True)
    U = (p + q) / (2 * den)
    scalar = (p - q) / (2 * den)
    U_forward = (p / x + q * x) / (2 * den)
    U_backward = (p * x + q / x) / (2 * den)
    scalar_forward = (p / x - q * x) / (2 * den)
    scalar_backward = (p * x - q / x) / (2 * den)
    check_zero((U_forward - U_backward) / 2 + (x - 1 / x) * scalar / 2)
    check_zero((scalar_forward - scalar_backward) / 2 + (x - 1 / x) * U / 2)
    checks.append({"name": "both_image_centered_differences", "scope": "Both thermal powers remain independent in the exact U and scalar centered-difference identities."})

    fixtures = []
    for N in [9, 12, 21, 36]:
        t = N // 3
        for xval in [Fraction(2591, 2592), Fraction(2593, 2592)]:
            def values(time):
                denominator = 2 * (xval**N + 1)
                forward = xval ** (N - time - 1)
                backward = xval ** (time - 1)
                return (forward + backward) / denominator, (forward - backward) / denominator

            U0, scalar0 = values(t)
            Up, scalarp = values(t + 1)
            Um, scalarm = values(t - 1)
            c1 = -12 * scalar0 / N**4
            c2 = 36 * U0 / N**4
            tau1 = 12 * (Up - Um) / N**4
            tau2 = -12 * (scalarp - scalarm) / N**4
            exact = c1 * tau2 - c2 * tau1
            r = max(xval, 1 / xval)
            hyperbolic = 72 * (r - 1 / r) * (r**t - r**(-t))
            hyperbolic /= N**8 * xval**2 * (r**N + 2 + r**(-N))
            exponential = 72 * (r - 1 / r) * r**(-2 * t) * (1 - r**(-2 * t))
            exponential /= N**8 * xval**2 * (1 + r**(-N))**2
            assert exact == hyperbolic == exponential and exact > 0
            fixtures.append({"N": N, "one_plus_m": str(xval), "determinant_sha256": sha256(str(exact).encode()).hexdigest()})
    checks.append({"name": "complete_original_zero_mode_determinant", "scope": "Eight exact original two-image fixtures, four admitted periods and both mass-cap endpoints; original c and centered T readouts are evaluated independently of the proposed bound.", "fixture_count": len(fixtures)})

    v, sh, mass_base, n = s.symbols("v sh mass_base n", nonzero=True)
    ph = 12 / (n**4 * mass_base * (v**3 + v**(-3)))
    hx, hz = (v + 1 / v) / 2, (v - 1 / v) / 2
    retained = ph**2 * (2 * hx * sh * hz + 2 * hz * sh * hx)
    hyper = 144 * sh * (v**2 - v**(-2)) / (n**8 * mass_base**2 * (v**3 + v**(-3))**2)
    exp_form = 144 * sh * v**(-4) * (1 - v**(-4)) / (n**8 * mass_base**2 * (1 + v**(-6))**2)
    check_zero(retained - hyper)
    check_zero(hyper - exp_form)
    checks.append({"name": "exact_hyperbolic_exponential_conversion", "scope": "Arbitrary v=exp(N omega_f/6)>1 and sh=sinh(omega_f)>0; exact full-image factor, with no asymptotic deletion."})

    image_ratio = (1 - Fraction(1, 4)) / (1 + Fraction(1, 8))**2
    assert image_ratio == Fraction(16, 27)
    assert 144 * image_ratio == Fraction(256, 3)
    checks.append({"name": "finite_massive_constant", "scope": "Exact rational 256/3 coefficient; analytic admission is N omega_f>=3 and exp(1)>2."})

    output = {
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit",
        "input_commit": registry["input_commit"],
        "source_pin_verified": True,
        "source_pin_checks_excluded_from_primary_count": True,
        "primary_grouped_exact_checks": len(checks),
        "checks": checks,
        "original_zero_mode_fixtures": fixtures,
        "full_physical_integral_evaluated": False,
        "positive_coupling_comparison_proved": False,
        "new_milestone_credit": 0,
    }
    (ROOT / "complete_zero_mode_determinant_floor_certificate.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"primary_grouped_exact_checks": len(checks), "source_pin_verified": True, "new_milestone_credit": 0}, indent=2))


if __name__ == "__main__":
    main()
