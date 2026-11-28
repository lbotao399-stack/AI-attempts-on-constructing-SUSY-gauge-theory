#!/usr/bin/env python3
"""Exact finite algebra checks; no interacting Wilson integral is evaluated."""

from fractions import Fraction as F
from hashlib import sha256, sha1
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parent


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def scale(a, u):
    return tuple(a * x for x in u)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def gamma(u):
    # Four complete spinor rows, each a full complex 2 by 2 matrix.
    return tuple(x if i < 16 else -x for i, x in enumerate(u))


def multiply_i(u):
    return tuple(z for j in range(0, len(u), 2)
                 for z in (-u[j + 1], u[j]))


def tensor_difference(u, v):
    return tuple(a * b - c * d
                 for a, c in zip(u, v) for b, d in zip(v, u))


def tensor_derivative(u, v, up, vp):
    return add(tensor_difference(up, v), tensor_difference(u, vp))


def gram(u, v):
    return dot(u, u) * dot(v, v) - dot(u, v) ** 2


def first_gram(u, v, up, vp):
    return (dot(up, up) * dot(v, v) + dot(u, u) * dot(vp, vp)
            + 2 * dot(up, u) * dot(v, vp)
            - dot(up, v) ** 2 - dot(u, vp) ** 2
            - 2 * dot(up, vp) * dot(u, v))


def readouts(x, d, b):
    c2, c1 = dot(x, x), dot(x, gamma(x))
    t2, t1 = dot(x, d), dot(gamma(x), d)
    b2, b1 = dot(x, b), dot(gamma(x), b)
    return c1, c2, t1, t2, b1, b2


def readout_derivatives(x, d, b, xp, dp, bp):
    c2p = 2 * dot(x, xp)
    c1p = dot(xp, gamma(x)) + dot(x, gamma(xp))
    t2p = dot(xp, d) + dot(x, dp)
    t1p = dot(gamma(xp), d) + dot(gamma(x), dp)
    b2p = dot(xp, b) + dot(x, bp)
    b1p = dot(gamma(xp), b) + dot(gamma(x), bp)
    return c1p, c2p, t1p, t2p, b1p, b2p


def normalized_data(x, d, b, xp, dp, bp):
    c1, c2, t1, t2, b1, b2 = readouts(x, d, b)
    c1p, c2p, t1p, t2p, b1p, b2p = readout_derivatives(
        x, d, b, xp, dp, bp)
    numerator = b1 * t2 - b2 * t1
    determinant = c1 * t2 - c2 * t1
    numerator_p = b1p * t2 + b1 * t2p - b2p * t1 - b2 * t1p
    determinant_p = c1p * t2 + c1 * t2p - c2p * t1 - c2 * t1p
    return (numerator / c2 ** 2, determinant / c2 ** 2,
            numerator_p / c2 ** 2 - 2 * numerator * c2p / c2 ** 3,
            determinant_p / c2 ** 2 - 2 * determinant * c2p / c2 ** 3)


def run():
    checks = []
    # Rational unit column with every real and imaginary matrix coordinate nonzero.
    coordinates = tuple(F(i, 37) for i in range(1, 32))
    square = dot(coordinates, coordinates)
    x = (F(1 - square, 1 + square),) + scale(F(2, 1 + square), coordinates)
    # A complete skew cyclic generator supplies a normalized first jet.
    xp = tuple(x[(i + 1) % 32] - x[(i - 1) % 32] for i in range(32))
    d = tuple(F((i * 7) % 19 - 9, 11) for i in range(32))
    b = tuple(F((i * i * 3) % 23 - 11, 17) for i in range(32))
    dp = tuple(F(2 * i - 17, 19) for i in range(32))
    bp = tuple(F((i * 5) % 17 - 8, 23) for i in range(32))
    assert len(x) == 4 * 2 * 2 * 2
    assert all(v != 0 for v in x)
    assert dot(x, x) == 1 and dot(x, xp) == 0
    assert gamma(gamma(x)) == x
    assert dot(gamma(x), d) == dot(x, gamma(d))
    # The real tensor product must not be replaced by a complex exterior product.
    assert dot(x, multiply_i(x)) == 0
    assert gram(x, multiply_i(x)) == 1
    assert dot(x, x) * dot(multiply_i(x), multiply_i(x)) - F(1) == 0
    checks.append("complete_four_spinor_real_pairing_and_complex_negative_control")

    c1, c2, t1, t2, b1, b2 = readouts(x, d, b)
    ax = tensor_difference(x, gamma(x))
    db = tensor_difference(d, b)
    xd = tensor_difference(x, d)
    numerator, determinant, numerator_p, determinant_p = normalized_data(
        x, d, b, xp, dp, bp)
    assert numerator == dot(ax, db) / 2
    assert determinant == -dot(ax, xd) / 2
    assert dot(ax, ax) / 2 == 1 - c1 ** 2
    assert dot(db, db) / 2 == gram(d, b)
    assert numerator ** 2 <= gram(x, gamma(x)) * gram(d, b)
    assert determinant ** 2 <= gram(x, gamma(x)) * gram(x, d)
    checks.append("longitudinal_sign_two_independent_full_products_and_value_bound")

    dbp = tensor_derivative(d, b, dp, bp)
    axp = tensor_derivative(x, gamma(x), xp, gamma(xp))
    xdp = tensor_derivative(x, d, xp, dp)
    for u, v, up, vp in [(d, b, dp, bp), (x, d, xp, dp),
                          (x, gamma(x), xp, gamma(xp))]:
        full = tensor_derivative(u, v, up, vp)
        assert dot(full, full) / 2 == first_gram(u, v, up, vp) >= 0
    assert first_gram(x, x, x, x) == 0
    assert first_gram(x, x, x, x) - 2 * dot(x, x) * dot(x, x) == -2
    checks.append("six_term_first_mark_Gram_and_omitted_term_negative_control")

    assert numerator_p == (dot(axp, db) + dot(ax, dbp)) / 2
    assert determinant_p == -(dot(axp, xd) + dot(ax, xdp)) / 2
    for u, v in [(axp, db), (ax, dbp), (axp, xd), (ax, xdp)]:
        assert dot(u, v) ** 2 <= dot(u, u) * dot(v, v)
    assert dot(axp, axp) / 2 == (
        2 * dot(xp, xp) - 2 * dot(xp, gamma(x)) ** 2
        - 2 * c1 * dot(xp, gamma(xp)))
    checks.append("complete_longitudinal_and_determinant_first_response_bounds")

    nu, nu_p = F(5, 7), F(4, 9)
    bm = add(b, scale(nu, d))
    bmp = add(bp, add(scale(nu, dp), scale(nu_p, d)))
    assert tensor_difference(d, bm) == db
    assert tensor_derivative(d, bm, dp, bmp) == dbp
    mu, mu_p = F(-7, 11), F(13, 17)
    bl = add(b, scale(mu, x))
    blp = add(bp, add(scale(mu, xp), scale(mu_p, x)))
    nl, dl, nlp, dlp = normalized_data(x, d, bl, xp, dp, blp)
    assert dl == determinant and dlp == determinant_p
    assert nl == numerator + mu * determinant
    assert nlp == numerator_p + mu_p * determinant + mu * determinant_p
    assert determinant != 0 and nl != numerator
    checks.append("parameter_dependent_mixing_cancellation_and_mass_shift_retention")

    scalar, scalar_p = F(11, 13), F(-3, 7)
    all_scaled = [scale(scalar, v) for v in [x, d, b]]
    jets_scaled = [add(scale(scalar, vp), scale(scalar_p, v))
                   for v, vp in zip([x, d, b], [xp, dp, bp])]
    assert normalized_data(*all_scaled, *jets_scaled) == (
        numerator, determinant, numerator_p, determinant_p)
    checks.append("complete_common_normalization_and_its_first_derivative_cancel")

    mass = F(-1, 2592)
    s1, s2 = -b1 - mass * c1, -b2 - mass * c2
    dc2, dc1 = s1 + 2 * t1, s2 + 2 * t2
    wronskian = c1 * dc1 - c2 * dc2
    assert 2 * (c1 * t2 - c2 * t1) == wronskian + c1 * b2 - c2 * b1
    assert F(1, 20736) / F(1, 4) == F(1, 5184)
    assert F(1, 2592) - F(1, 5184) == F(1, 5184)
    assert -F(1, 2592) + F(1, 5184) == -F(1, 5184)
    checks.append("original_Ward_determinant_identity_and_rational_endpoint_costs")

    quotient = numerator / determinant
    quotient_p = (numerator_p * determinant - numerator * determinant_p) / determinant ** 2
    assert quotient_p == (numerator_p - quotient * determinant_p) / determinant
    shifted_qp = (nlp - (nl / dl) * dlp) / dl
    assert shifted_qp == quotient_p + mu_p
    assert (F(1) + shifted_qp) - (F(1) + quotient_p) == mu_p
    # The bare cubic coefficient is 1/beta; retain its explicit derivative.
    beta = F(9, 2)
    assert -1 / beta ** 2 == -F(4, 81)
    checks.append("normalized_mass_quotient_full_response_and_explicit_cubic_coefficient")

    registry = json.loads((ROOT / 'source_registry.json').read_text())
    pins = []
    for entry in registry['sources']:
        if 'local_path' not in entry:
            continue
        data = (ROOT / entry['local_path']).read_bytes()
        assert sha256(data).hexdigest() == entry['sha256']
        assert sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == entry['git_blob']
        pins.append(entry['local_path'])
    assert len(checks) == 8
    return {
        'input_commit': '1f014a7797c1b7c8b9208652b4343c710bf8ae8f',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/longitudinal_mass',
        'scope': 'Complete finite algebra fixtures for the all-state analytic physical Gram theorem',
        'status': 'passed',
        'declared_grouped_exact_checks': len(checks),
        'checks': checks,
        'fixture_spinor_rows': 4,
        'fixture_complex_matrix_size_per_row': [2, 2],
        'fixture_real_coordinates': 32,
        'independent_tensor_coordinates': 1024,
        'source_pin_checks_excluded_from_primary_count': len(pins),
        'source_pins_verified': pins,
        'exact_endpoint_arithmetic': {'denominator_margin': '1/4',
                                     'longitudinal_target': '1/20736',
                                     'mass_shift_margin': '1/5184'},
        'actual_quantitative_Gram_targets_proved': False,
        'actual_physical_integrals_evaluated': [],
        'actual_tuned_mass_established': False,
        'new_credit': '0'
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    certificate = json.dumps(run(), indent=2, sort_keys=False) + '\n'
    path = ROOT / 'complete_longitudinal_mass_gram_certificate.json'
    if args.write:
        path.write_text(certificate)
    else:
        assert path.read_text() == certificate, 'Frozen certificate differs from replay'
    print(certificate, end='')
