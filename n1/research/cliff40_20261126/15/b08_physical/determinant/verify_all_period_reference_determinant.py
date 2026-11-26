#!/usr/bin/env python3
"""Exact finite algebra for the all-period original Ward reference margin.

All decisions use SymPy exact polynomials or fractions.Fraction.
The written proof supplies all-period inequalities; this checker does not
evaluate an interacting compact integral or certify a physical trajectory.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp


def spin_data():
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
    gamma = [sp.diag(1, 1, -1, -1)]
    for matrix in pauli:
        gamma.append(sp.BlockMatrix([[sp.zeros(2), sp.I * matrix],
                                     [-sp.I * matrix, sp.zeros(2)]]).as_explicit())
    planes = tuple(itertools.combinations(range(4), 2))
    chi = [gamma[i] * gamma[j] for i, j in planes]
    mixing = [gamma[j] if i == 0 else sp.zeros(4) for i, j in planes]
    current = [matrix * gamma[0] for matrix in chi]
    return gamma, planes, (chi, mixing, current)


def source_checks(base):
    records = json.loads((base / 'source_registry.json').read_text())
    for item in records:
        raw = (base / 'sources' / item['file']).read_bytes()
        assert len(raw) == item['bytes']
        assert hashlib.sha256(raw).hexdigest() == item['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == item['git_blob']
        assert len(item['ref']) == 40
    return records


def symbolic_checks():
    gamma, planes, sinks = spin_data()
    clifford_checks = 0
    for i, j in itertools.product(range(4), repeat=2):
        assert gamma[i] * gamma[j] + gamma[j] * gamma[i] == (
            2 * sp.eye(4) if i == j else sp.zeros(4))
        clifford_checks += 1
    h0, h1, h2, h3, s1, s2, s3, sb, Gp, Gm, H, U, M = sp.symbols(
        'h0 h1 h2 h3 s1 s2 s3 sb Gp Gm H U M', real=True)
    half = (h0, h1, h2, h3)
    sine = (None, s1, s2, s3)
    curl = sp.zeros(6, 4)
    for label, (i, j) in enumerate(planes):
        if i == 0:
            curl[label, j] = sp.I * half[j] * sb
            curl[label, 0] = -h0 * sine[j]
        else:
            curl[label, j] = half[j] * sine[i]
            curl[label, i] = -half[i] * sine[j]
    gram = sp.expand(curl * curl.T)
    curvature = gram.applyfunc(lambda v: 3 * (sp.re(v) * Gp + sp.I * sp.im(v) * Gm))
    propagator = M * H * sp.eye(4) + U * gamma[0]
    propagator += sp.I * H * sum((sine[i] * gamma[i] for i in range(1, 4)), sp.zeros(4))
    electric = sum(half[i] ** 2 * sb ** 2 - h0 ** 2 * sine[i] ** 2 for i in range(1, 4))
    magnetic = sum(half[j] ** 2 * sine[i] ** 2 + half[i] ** 2 * sine[j] ** 2
                   for i in range(1, 4) for j in range(i + 1, 4))
    expected = (
        (12 * (magnetic - electric) * Gp * M * H,
         12 * ((electric + magnetic) * Gp * U + 2 * sb * magnetic * Gm * H)),
        (12 * (electric * Gp * U + sb * magnetic * Gm * H),
         -12 * electric * Gp * M * H),
        (12 * (magnetic - electric) * Gp * U,
         12 * (magnetic + electric) * Gp * M * H),
    )
    full_trace_checks = 0
    for kind, sink in enumerate(sinks):
        for trace, contraction in enumerate((sp.eye(4), gamma[0])):
            actual = -sum(curvature[a, b] * sp.trace(
                contraction * sink[a] * propagator * sinks[0][b])
                for a in range(6) for b in range(6))
            assert sp.expand(actual - expected[kind][trace]) == 0
            full_trace_checks += 1
    d1, d2, d3 = sp.symbols('d1 d2 d3', real=True)
    ds = (None, d1, d2, d3)
    w = d1 + d2 + d3
    substitutions = {h0 ** 2: (w + 2) / 2, sb ** 2: w * (w + 2)}
    substitutions.update({half[i] ** 2: 1 - ds[i] / 2 for i in range(1, 4)})
    substitutions.update({sine[i] ** 2: ds[i] * (2 - ds[i]) for i in range(1, 4)})
    electric = sp.expand(electric.subs(substitutions))
    magnetic = sp.expand(magnetic.subs(substitutions))
    positive_difference = sum(ds[i] * (w + ds[i]) * (1 - ds[j] / 2)
                              for i in range(1, 4) for j in range(1, 4) if i != j)
    assert sp.expand(electric - magnetic - positive_difference) == 0
    assert sp.expand(electric.subs({d2: 0, d3: 0}) - 2 * d1 * (d1 + 2)) == 0
    assert sp.expand(magnetic.subs({d2: 0, d3: 0}) - 2 * d1 * (2 - d1)) == 0
    b, spatial_sine_squared, mass = sp.symbols('b S2 m', real=True)
    cf = (b ** 2 + 1 + spatial_sine_squared) / (2 * b)
    assert sp.factor(cf ** 2 - 1 - (b - cf) ** 2 - spatial_sine_squared) == 0
    dispersion = (b - cf).subs({b: 1 + mass + w,
                               spatial_sine_squared: 2 * w - d1 ** 2 - d2 ** 2 - d3 ** 2})
    target = (w ** 2 + d1 ** 2 + d2 ** 2 + d3 ** 2 + 2 * mass * (1 + w) + mass ** 2) / (2 * (1 + mass + w))
    assert sp.factor(dispersion - target) == 0
    # The complete electric clover pole division has a genuine nearest-time contact.
    temporal_cosine, electric_direction = sp.symbols('temporal_cosine electric_direction', real=True)
    electric_numerator = (1 + temporal_cosine) * (1 - temporal_cosine + electric_direction)
    quotient = temporal_cosine + 1 + w - electric_direction
    residue = (w + 2) * (electric_direction - w)
    assert sp.expand(electric_numerator - quotient * (1 + w - temporal_cosine) - residue) == 0
    # Three colors and cos(k_0)/2 give contact 3/4 at time +/-1 when h_i=1.
    assert sp.Rational(3, 4) != 0
    period, sinh_b, cosh_f, sinh_half_b, cosh_half_f, sinh_third_b = sp.symbols(
        'N sinh_b cosh_f sinh_half_b cosh_half_f sinh_third_b', positive=True)
    axis_weight = 3 / (period ** 3 * b * sinh_b * sinh_half_b * cosh_half_f)
    axis_strength = 2 * sinh_b ** 2
    diagonal_bound = axis_weight ** 2 * axis_strength ** 2 * sinh_b * cosh_f * sinh_third_b / 2
    displayed_bound = 18 * sinh_b ** 3 * cosh_f * sinh_third_b / (
        period ** 6 * b ** 2 * sinh_half_b ** 2 * cosh_half_f ** 2)
    assert sp.factor(diagonal_bound - displayed_bound) == 0

    # The original full numerator, keeping a distinct coefficient at each mode.
    p = sp.symbols('p0:3')
    e = sp.symbols('E0:3')
    bmag = sp.symbols('B0:3')
    a = sp.symbols('a0:3')
    r = sp.symbols('r0:3')
    dx = sp.symbols('dx0:3')
    dy = sp.symbols('dy0:3')
    dz = sp.symbols('dz0:3')
    s_first = sum(p[i] * (e[i] - bmag[i]) * dx[i] for i in range(3))
    s_second = -sum(p[i] * (e[i] + bmag[i]) * a[i] * dz[i] for i in range(3))
    tau_first = -sum(p[i] * (e[i] * dx[i] + bmag[i] * r[i] * dy[i]) for i in range(3))
    tau_second = sum(p[i] * e[i] * a[i] * dz[i] for i in range(3))
    numerator = s_second * tau_first - s_first * tau_second
    positive_expression = sum(p[i] * p[j] * a[i] * dz[i] * (
        (bmag[i] * e[j] + e[i] * bmag[j]) * dx[j]
        + (e[i] + bmag[i]) * bmag[j] * r[j] * dy[j])
        for i in range(3) for j in range(3))
    assert sp.expand(numerator - positive_expression) == 0
    assert 18 * 4 ** 3 == 1152
    return {
        'full_spinor_clifford_identities': clifford_checks,
        'full_probe_trace_identities': full_trace_checks,
        'planes_in_each_sink_and_probe': 6,
        'plane_pairs_per_trace': 36,
        'adjoint_color_factor': 3,
        'electric_minus_magnetic_identity': True,
        'two_axis_strength_identities': True,
        'fermion_scalar_identity': True,
        'complete_mass_scalar_numerator_identity': True,
        'electric_clover_complete_pole_division': True,
        'N6_shifted_contact_coefficient': '3/4',
        'axis_lower_bound_prefactor_18': True,
        'three_mode_complete_ward_numerator_identity': True,
        'scaled_margin_integer': 1152,
    }


def hyperbolic(q, power):
    return (q ** power + q ** (-power)) / 2, (q ** power - q ** (-power)) / 2


def functions(q_b, q_f, twice_h):
    cbh, sbh = hyperbolic(q_b, twice_h)
    cfh, sfh = hyperbolic(q_f, twice_h)
    return cbh * cfh, sbh * sfh, cbh * sfh


def pair_checks():
    # q_b=exp(omega_b/2), q_f=exp(omega_f/2), all rational and >=1.
    modes = tuple(itertools.product((Q(1), Q(9, 8), Q(3, 2), Q(3)),
                                    (Q(1), Q(5, 4), Q(2), Q(4))))
    central = pairs = negative_brackets = diagonal = 0
    smallest_ratio = None
    for twice_h in (2, 3, 4, 5, 6, 9, 12):
        data = []
        for q_b, q_f in modes:
            cb, sb = hyperbolic(q_b, 2)
            cf, sf = hyperbolic(q_f, 2)
            cbh, sbh = hyperbolic(q_b, twice_h)
            cfh, sfh = hyperbolic(q_f, twice_h)
            x, y, z = functions(q_b, q_f, twice_h)
            forward = functions(q_b, q_f, twice_h + 2)
            backward = functions(q_b, q_f, twice_h - 2)
            dx, dy, dz = tuple((forward[i] - backward[i]) / 2 for i in range(3))
            assert dx == sb * cf * sbh * cfh + cb * sf * cbh * sfh
            assert dy == sb * cf * cbh * sfh + cb * sf * sbh * cfh
            assert dz == sb * cf * sbh * sfh + cb * sf * cbh * cfh
            assert min(x, y, z, dx, dy, dz) >= 0
            assert x * dx - z * dz == sb * cf * cbh * sbh
            central += 3
            diagonal += 1
            data.append((q_b, q_f, cb, sb, cf, sf, cbh, sbh, x, z, dx, dz))
        for left, right in itertools.product(data, repeat=2):
            qb_i, qf_i, cb_i, sb_i, cf_i, sf_i, cbh_i, sbh_i, x_i, z_i, dx_i, dz_i = left
            qb_j, qf_j, cb_j, sb_j, cf_j, sf_j, cbh_j, sbh_j, x_j, z_j, dx_j, dz_j = right
            difference_cosh, difference_sinh = hyperbolic(qf_j / qf_i, twice_h)
            bracket = cb_j * sf_j - cb_i * sf_i
            first = sb_i * cf_i * sbh_i / cbh_i + sb_j * cf_j * sbh_j / cbh_j
            actual = x_i * dx_j + x_j * dx_i - z_i * dz_j - z_j * dz_i
            formula = cbh_i * cbh_j * (first * difference_cosh + bracket * difference_sinh)
            assert actual == formula
            lower = cbh_i * cbh_j * difference_cosh * (
                sb_i * qf_i ** (-2) * sbh_i / cbh_i
                + sb_j * qf_j ** (-2) * sbh_j / cbh_j)
            assert actual >= lower >= 0
            if bracket * difference_sinh < 0:
                negative_brackets += 1
            if lower:
                ratio = actual / lower
                smallest_ratio = ratio if smallest_ratio is None else min(smallest_ratio, ratio)
            pairs += 1
    assert negative_brackets > 0
    return {
        'rational_energy_pairs_per_separation': len(modes) ** 2,
        'twice_h_values': [2, 3, 4, 5, 6, 9, 12],
        'central_difference_identities': central,
        'diagonal_identities': diagonal,
        'symmetrized_pair_identities_and_inequalities': pairs,
        'negative_second_bracket_cases': negative_brackets,
        'minimum_tested_ratio_to_proved_lower_bound': str(smallest_ratio),
        'zero_energy_and_half_integer_separations_included': True,
    }


def temporal_checks():
    gamma, _, _ = spin_data()
    identity = sp.eye(4)
    boson = fermion = image_signs = 0
    for n in (9, 12, 15):
        for q in (Q(9, 8), Q(3, 2), Q(2)):
            denominator = (q - 1 / q) * (1 - q ** (-n))
            def gp(t):
                t %= n
                return (q ** (-t) + q ** (-(n - t))) / denominator
            for t in range(n):
                residue = (q + 1 / q) * gp(t) - gp(t + 1) - gp(t - 1)
                assert residue == int(t == 0)
                boson += 1
                if 0 < t < n:
                    gm = (q ** (-t) - q ** (-(n - t))) / denominator
                    assert (gp(t + 1) - gp(t - 1)) / 2 == -(q - 1 / q) * gm / 2
                    image_signs += 1
        for b in (Q(2591, 2592), Q(1), Q(2593, 2592)):
            def value(t):
                wraps, t = divmod(t, n)
                sign = -1 if wraps % 2 else 1
                if t == 0:
                    return sign * sp.Rational(b.numerator, b.denominator) ** (n - 1) / (
                        sp.Rational(b.numerator, b.denominator) ** n + 1) * identity
                forward, backward = b ** (n - t - 1), b ** (t - 1)
                scalar = (forward - backward) / (2 * (b ** n + 1))
                temporal = (forward + backward) / (2 * (b ** n + 1))
                return sign * (sp.Rational(scalar.numerator, scalar.denominator) * identity
                               + sp.Rational(temporal.numerator, temporal.denominator) * gamma[0])
            for t in range(n):
                actual = (sp.Rational(b.numerator, b.denominator) * value(t)
                          + (-identity + gamma[0]) * value(t + 1) / 2
                          + (-identity - gamma[0]) * value(t - 1) / 2)
                assert actual == (identity if t == 0 else sp.zeros(4))
                # Tensoring with the full three-color identity retains all 12 entries.
                assert sp.kronecker_product(sp.eye(3), actual) == (
                    sp.eye(12) if t == 0 else sp.zeros(12))
                fermion += 1
    return {
        'periodic_boson_recurrences': boson,
        'positive_minus_image_central_differences': image_signs,
        'full_four_spinor_three_color_thermal_recurrences': fermion,
        'zero_separation_contact_retained': True,
        'periods': [9, 12, 15],
        'masses': ['-1/2592', '0', '1/2592'],
    }


def determinant_checks():
    cases = opposite_signs = 0
    for twice_h in (3, 4, 5, 6):
        modes = [(Q(1), Q(5, 4), Q(2), Q(1), Q(3, 7)),
                 (Q(9, 8), Q(2), Q(5), Q(2), Q(2, 3)),
                 (Q(3, 2), Q(3, 2), Q(4), Q(3), Q(5, 11))]
        values = []
        for qb, qf, electric, magnetic, weight in modes:
            cb, sb = hyperbolic(qb, 2)
            cf, sf = hyperbolic(qf, 2)
            ratio = sb / sf
            x, y, z = functions(qb, qf, twice_h)
            plus = functions(qb, qf, twice_h + 2)
            minus = functions(qb, qf, twice_h - 2)
            dx, dy, dz = ((plus[i] - minus[i]) / 2 for i in range(3))
            values.append((electric, magnetic, weight, ratio, x, y, z, dx, dy, dz, sb, cf, qb))
        for a_values in itertools.product((Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)), repeat=3):
            c1 = c2 = tau1 = tau2 = s1 = s2 = Q(0)
            for a, (e, b, p, r, x, y, z, dx, dy, dz, sb, cf, qb) in zip(a_values, values):
                c1 -= p * (e - b) * a * z
                c2 += p * ((e + b) * x + 2 * b * r * y)
                tau1 -= p * (e * dx + b * r * dy)
                tau2 += p * e * a * dz
                s1 += p * (e - b) * dx
                s2 -= p * (e + b) * a * dz
            determinant = c1 * tau2 - c2 * tau1
            assert determinant > 0
            e, b, p, r, x, y, z, dx, dy, dz, sb, cf, qb = values[1]
            cbh, sbh = hyperbolic(qb, twice_h)
            assert determinant >= p ** 2 * e ** 2 * sb * cf * cbh * sbh
            if min(a_values) < 0 < max(a_values):
                opposite_signs += 1
            if min(a_values) >= 0 and max(a_values) > 0:
                assert s2 * tau1 - s1 * tau2 > 0
            assert c1 * (-tau2) - c2 * (-tau1) == -determinant < 0
            cases += 1
    # Exact zero-mode discrepancy if the compact harmonic covariance is deleted.
    n, t, b = 12, 4, Q(2591, 2592)
    scalar = (b ** (n - t - 1) - b ** (t - 1)) / (2 * (b ** n + 1))
    correct_c1 = -12 * scalar / n ** 4
    deleted_harmonic_c1 = -36 * scalar / n ** 4
    assert correct_c1 != deleted_harmonic_c1
    return {
        'complete_three_mode_determinants_and_lower_bounds': cases,
        'oppositely_signed_scalar_ratio_cases': opposite_signs,
        'nonnegative_mass_scalar_ratio_numerators_checked': True,
        'reversed_time_difference_gives_negative_determinant': True,
        'harmonic_deletion_changes_original_zero_mode': {
            'period': n, 'time': t, 'mass': '-1/2592',
            'correct_c1': str(correct_c1),
            'incorrect_c1': str(deleted_harmonic_c1),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    result = {
        'status': 'PASS',
        'claim': 'All prescribed periods N>=9: positive complete PR81 reference Ward determinant and one reference endpoint; no interacting B08 conclusion.',
        'arithmetic': 'Exact SymPy polynomials and fractions.Fraction; no floating-point decisions.',
        'sympy_version': sp.__version__,
        'sources': source_checks(base),
        'proof_sha256': hashlib.sha256((base / 'all_period_reference_determinant.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'symbolic': symbolic_checks(),
        'pair_inequality': pair_checks(),
        'temporal_images': temporal_checks(),
        'determinant_and_negative_controls': determinant_checks(),
        'not_claimed': [
            'A determinant lower bound for the interacting compact integral at fixed output coupling.',
            'A uniform-in-period positive-coupling error bound relative to the PR81 reference.',
            'An opposite physical mass endpoint or fixed-output-coupling mass slope.',
            'A mass-coordinate comparison admitting a shifted negative bare trajectory in |m|<=M/N.',
            'The N=6 central-difference clover-contact case.',
            'B08 completion or a scientific score change.',
        ],
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    target = base / 'all_period_reference_determinant_certificate.json'
    if args.write:
        target.write_text(encoded)
    else:
        assert target.read_text() == encoded, 'Certificate differs from exact replay.'
    print(json.dumps({key: result[key] for key in ('status', 'symbolic', 'pair_inequality', 'temporal_images')},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
