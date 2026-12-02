#!/usr/bin/env python3
"""Exact original-reader transport calculations on complete native fixtures.

The old immutable helper module supplies only complete matrix/source utilities.
Its previous tests are neither invoked nor counted. This is finite algebra,
not an evaluation of the interacting Wilson--Majorana measure.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import sympy as s

GROUPS = Counter()
DETAILS = Counter()
ROOT_TWO = s.sqrt(2)
SHARP = s.Rational(8, 3) * (3 - 2 * ROOT_TWO)


def check(value, group):
    if value is not True and value != s.true:
        raise AssertionError(group)
    GROUPS[group] += 1


def equal(left, right, group):
    check(s.cancel(s.expand(left - right)) == 0, group)


def nonnegative(value, group):
    value = s.expand(value)
    if value.is_Rational:
        check(value >= 0, group)
        return
    constant = value.coeff(ROOT_TWO, 0)
    radical = value.coeff(ROOT_TWO)
    check(constant.is_Rational and radical.is_Rational
          and s.expand(value - constant - radical * ROOT_TWO) == 0,
          group + ': exact quadratic field')
    if radical >= 0:
        result = constant >= 0 or 2 * radical**2 >= constant**2
    else:
        result = constant >= 0 and constant**2 >= 2 * radical**2
    check(result, group)


def same_mark(left, right, group):
    for a in range(4):
        check((left[a] - right[a]).applyfunc(s.expand) == s.zeros(4), group)


def scalar_algebra():
    r, q = s.symbols('r q', positive=True)
    delta = (r**2 - q**2) / (2 * r * q)
    average = (r**2 + q**2) / (2 * r * q)
    for gamma in [-1, 1]:
        native = ((q / 2 - r) / (r + q / 2) if gamma == 1
                  else (q - r / 2) / (q + r / 2))
        spatial = q / (r + q / 2) if gamma == 1 else -r / (q + r / 2)
        covariant = (-4 * delta - 3 * gamma) / (4 * average + 5)
        equal(native, covariant, 'both complete native spectral blocks')
        equal(spatial, native + gamma, 'actual spatial multiplier equals electric plus gamma')
        equal(-(average + s.Rational(5, 4)) * native,
              delta + s.Rational(3, 4) * gamma,
              'actual heavy electric coefficient cancels denominator')
        equal(-(average + s.Rational(5, 4)) * spatial
              - delta + (average + s.Rational(1, 2)) * gamma, 0,
              'both original heavy spatial cancellations')
        equal(native.subs(r, q) + s.Rational(1, 3) * gamma, 0,
              'equal eigenvalues retain gamma factor')
    y = s.symbols('y', real=True)
    factor = 4 * (1 - y**2) / (3 * (3 - y))
    equal(SHARP - factor,
          4 * (y - (3 - 2 * ROOT_TWO))**2 / (3 * (3 - y)),
          'exact radical sharp derivative constant')
    equal(factor.subs(y, 3 - 2 * ROOT_TWO), SHARP,
          'sharp derivative constant attained')
    nonnegative(s.Rational(1, 2) - SHARP,
                'sharp derivative constant strictly below one half')
    equal((ROOT_TWO - 1) / (ROOT_TWO + 1), 3 - 2 * ROOT_TWO,
          'sharp transfer eigenvalue ratio')
    # The positive-frequency block with gamma=-1 attains the ratio.
    delta_sharp = (ROOT_TWO - 1 / ROOT_TWO) / 2
    average_sharp = (ROOT_TWO + 1 / ROOT_TWO) / 2
    scalar_sharp = (-4 * delta_sharp + 3) / (4 * average_sharp + 5)
    equal((scalar_sharp - s.Rational(1, 3))**2,
          SHARP**2 * delta_sharp**2, 'sharp original block equality')
    for ratio in [s.Rational(1, 4), s.Rational(1, 2), s.Rational(2, 3),
                  s.Integer(1), s.Rational(3, 2), s.Integer(2), s.Integer(4)]:
        d = (ratio - 1 / ratio) / 2
        c = (ratio + 1 / ratio) / 2
        for gamma in [-1, 1]:
            a = (-4 * d - 3 * gamma) / (4 * c + 5)
            nonnegative(1 - a*a, 'exact scalar electric contraction')
            nonnegative(4 - (a + gamma)**2, 'exact scalar spatial contraction')
            nonnegative(SHARP**2 * d*d - (a + s.Rational(1, 3) * gamma)**2,
                        'exact scalar derivative comparison')


def fixture(old, n, eigenvalue, amplitude, phase, mode):
    old.EIGENVALUES = [s.Integer(1), eigenvalue, eigenvalue, s.Integer(1)]
    eigenvalues = old.EIGENVALUES
    t = n // 3
    partition = sum(value**n for value in eigenvalues)

    def pieces(x, y, clock=t):
        return [s.expand(eigenvalues[q]**(n-clock-2)
                         * eigenvalues[r]**(clock-2)
                         * sum(s.conjugate(x[a][r, q]) * y[a][r, q]
                               for a in range(4)) / (n**3 * partition))
                for r in range(4) for q in range(4)]

    def inner(x, y, clock=t):
        return s.expand(sum(pieces(x, y, clock)))

    def spectral(x, kind):
        result = [s.zeros(4) for _ in range(4)]
        gamma_x = old.rows(old.GAMMA, x)
        for r in range(4):
            for q in range(4):
                left, right = eigenvalues[r], eigenvalues[q]
                delta = (left/right - right/left) / 2
                average = (left/right + right/left) / 2
                ordinary = -4 * delta / (4 * average + 5)
                gamma = -3 / (4 * average + 5)
                if kind == 'spatial':
                    gamma += 1
                elif kind == 'average':
                    ordinary, gamma = average, 0
                elif kind == 'heavy_spatial':
                    ordinary, gamma = -delta, average + s.Rational(1, 2)
                for a in range(4):
                    result[a][r, q] = s.expand(ordinary * x[a][r, q]
                                               + gamma * gamma_x[a][r, q])
        return result

    chi = old.add(old.pair(amplitude * old.U_MINUS, 0, 1),
                  old.pair(old.U_PLUS, 3, 2))
    dc = old.derivative(chi)
    null = old.rows(old.GAMMA, chi)
    electric = old.add(old.scale(s.Rational(1, 2), chi),
                       old.scale(mode, old.rows(old.GAMMA, dc)),
                       old.scale(phase, old.pair(s.I * old.U_MINUS, 0, 1)))
    magnetic = old.add(chi, old.scale(-1, electric))
    spatial = old.add(old.scale(2, chi), old.scale(s.Rational(2, 5), dc),
                     old.pair(s.I * old.U_PLUS, 3, 2),
                     old.scale(s.Rational(1, 3), old.pair(old.COHERENT * old.U_PLUS, 0, 1)))
    c2 = inner(chi, chi)
    c1 = inner(chi, null)
    gp = -inner(chi, dc)
    a1 = inner(chi, old.rows(old.GAMMA, dc))
    weight = gp * s.eye(4) + a1 * old.GAMMA

    def weighted(x, y):
        return inner(x, old.rows(weight, y))

    w = weighted(null, null)

    def perpendicular(x):
        return old.add(x, old.scale(-weighted(null, x) / w, null))

    gap = gp**2 - a1**2
    j = gp * c1 + a1 * c2
    d_square = weighted(dc, dc)
    check(gp > 0 and gp >= abs(a1) and w > 0,
          'actual nonzero positive Ward weights in complete fixtures')
    DETAILS['semidefinite_fixtures' if gap == 0 else 'definite_fixtures'] += 1
    equal(weighted(dc, null), 0, 'complex null pairing before transport')
    equal(d_square,
          (gp * (inner(chi, chi, t+2) + inner(chi, chi, t-2) - 2*c2)
           + a1 * (inner(chi, null, t+2) + inner(chi, null, t-2) - 2*c1)) / 4,
          'original three-clock derivative square')
    transported_null = spectral(null, 'electric')
    leaked_null = perpendicular(transported_null)
    leakage_square = weighted(leaked_null, leaked_null)
    nonnegative(w - weighted(transported_null, transported_null),
                'complete electric transport contraction')
    numerator = old.add(old.scale(4, old.rows(old.GAMMA, dc)),
                        old.scale(3, chi))
    equal(weighted(numerator, numerator), 16*d_square + 9*w,
          'whole numerator enlarged before null cross cancellation')
    nonnegative((16*d_square + 9*w)/81 - weighted(transported_null, transported_null),
                'uniform denominator bound on complete numerator')
    nonnegative(w - leakage_square, 'complete null leakage contraction bound')
    nonnegative(s.Rational(16, 81)*d_square + w/9 - leakage_square,
                'actual reader derivative leakage bound')
    equal(leakage_square, weighted(transported_null, transported_null)
          - s.conjugate(weighted(null, transported_null))*weighted(null, transported_null)/w,
          'full complex transported null variance')

    error = old.add(transported_null, old.scale(s.Rational(1, 3), chi))
    error_perp = perpendicular(error)
    current_perp = perpendicular(chi)
    current_square = weighted(current_perp, current_perp)
    error_square = weighted(error_perp, error_perp)
    equal(current_square, w-j*j/w, 'actual current Schur complement in sharp bound')
    nonnegative(SHARP**2*d_square - weighted(error, error),
                'sharp derivative error bound on complete native trace')
    nonnegative(weighted(error, error)-error_square,
                'subtraction retains sharp derivative bound')
    cross = weighted(current_perp, error_perp)
    nonnegative(current_square*error_square-s.conjugate(cross)*cross,
                'complete triangle cross pairing for sharp leakage bound')
    equal(leakage_square, current_square/9+error_square-s.Rational(2, 3)*s.re(cross),
          'complete sharp leakage decomposition retains cross term')

    two = [electric, magnetic]
    gram = s.Matrix(2, 2, lambda i, h: inner(two[i], two[h]))
    reader = s.Matrix(2, 2, lambda i, h: inner(two[i], old.rows(old.GAMMA, two[h])))
    matrix = gp*gram+a1*reader
    other = gp*reader+a1*gram
    electric_pairing = other[0, 0]+other[1, 0]
    alpha_e = weighted(null, electric)/w
    alpha_s = weighted(null, spatial)/w
    equal(alpha_e, electric_pairing/w, 'actual color-contracted electric Gram null coefficient')
    if s.im(alpha_e) != 0 or s.im(alpha_s) != 0:
        DETAILS['nonreal_integrated_coefficients'] += 1
    electric_perp = perpendicular(electric)
    equal(weighted(electric_perp, electric_perp),
          matrix[0, 0]-s.conjugate(electric_pairing)*electric_pairing/w,
          'actual electric transverse four-reader Gram entry')
    actual_e_leak = old.scale(alpha_e, leaked_null)
    actual_e_leak_square = weighted(actual_e_leak, actual_e_leak)
    gram_factor = s.conjugate(electric_pairing)*electric_pairing/w**2
    nonnegative(gram_factor-actual_e_leak_square/w,
                'electric leakage relative bound from original Gram and contraction')
    nonnegative(gram_factor*(s.Rational(16, 81)*d_square/w+s.Rational(1, 9))
                - actual_e_leak_square/w,
                'electric leakage relative bound from original Gram and clocks')
    direct_e = perpendicular(spectral(electric, 'electric'))
    transported_perp_e = perpendicular(spectral(electric_perp, 'electric'))
    same_mark(direct_e, old.add(transported_perp_e, actual_e_leak),
              'entire actual electric transport with retained null leakage')
    nonnegative(weighted(electric_perp, electric_perp)
                - weighted(transported_perp_e, transported_perp_e),
                'complete transverse electric input contraction')
    e_cross = weighted(transported_perp_e, actual_e_leak)
    nonnegative(weighted(transported_perp_e, transported_perp_e)*actual_e_leak_square
                - s.conjugate(e_cross)*e_cross,
                'entire electric transport triangle bound')

    force = old.add(spectral(electric, 'electric'), spectral(spatial, 'spatial'))
    sum_null = perpendicular(old.add(old.scale(alpha_e, transported_null),
                                    old.scale(alpha_s, spectral(null, 'spatial'))))
    combined = old.add(old.scale((2*alpha_s-alpha_e)/3, current_perp),
                       old.scale(alpha_e+alpha_s, error_perp))
    same_mark(sum_null, combined, 'correlated original electric and spatial null leakage')
    same_mark(perpendicular(force),
              old.add(perpendicular(spectral(electric_perp, 'electric')),
                      perpendicular(spectral(perpendicular(spatial), 'spatial')),
                      sum_null), 'complete force includes both transverse sources and leakage')

    heavy_null = old.add(old.rows(old.GAMMA, dc), old.scale(s.Rational(3, 4), chi))
    weighted_null = old.add(old.scale(-1, spectral(transported_null, 'average')),
                            old.scale(s.Rational(-5, 4), transported_null))
    same_mark(weighted_null, heavy_null, 'actual heavy transport of complete null source')
    heavy_null_perp = perpendicular(heavy_null)
    heavy_square = weighted(heavy_null_perp, heavy_null_perp)
    equal(heavy_square, d_square+s.Rational(9, 16)*w
          -(-gap+s.Rational(3, 4)*j)**2/w,
          'exact heavy leakage in original readers and neighboring clocks')
    spatial_null = old.scale(alpha_s, null)
    from_force = spectral(spatial_null, 'spatial')
    canceled = old.add(old.scale(-1, spectral(from_force, 'average')),
                        old.scale(s.Rational(-5, 4), from_force),
                        spectral(spatial_null, 'heavy_spatial'))
    same_mark(canceled, [s.zeros(4) for _ in range(4)],
              'original heavy spatial null pieces cancel before norms')
    heavy_electric = old.add(old.derivative(electric),
                             old.scale(s.Rational(3, 4), old.rows(old.GAMMA, electric)))
    restored = old.add(old.scale(-1, spectral(force, 'average')),
                       old.scale(s.Rational(-5, 4), force),
                       spectral(spatial, 'heavy_spatial'))
    same_mark(restored, heavy_electric,
              'complete substitution returns original heavy electric source')

    residual = old.add(dc, old.scale(s.Rational(3, 4),
                       old.rows(old.GAMMA, old.add(electric, old.scale(-1, magnetic)))))
    residual_perp = perpendicular(residual)
    v = s.expand(matrix.det()/w)
    p = s.re(weighted(dc, old.rows(old.GAMMA, electric)))
    equal(weighted(residual_perp, residual_perp), d_square+3*p+s.Rational(9, 4)*v,
          'same complete compensated criterion after transport analysis')
    difference = old.add(magnetic, old.scale(-1, electric))
    arrays = [list(map(s.re, pieces(x, y))) for x, y in
              [(dc, electric), (dc, old.rows(old.GAMMA, electric)),
               (dc, difference), (dc, old.rows(old.GAMMA, difference))]]
    history_p = sum(arrays[3][i]*arrays[0][h]-arrays[2][i]*arrays[1][h]
                    for i in range(16) for h in range(16))
    equal(p, history_p, 'two complete independent ordered Ward histories')
    DETAILS['independent_ordered_history_pairs'] += 256
    if phase == 0 and mode == s.Rational(-2, 3) and gap > 0:
        equal(weighted(residual_perp, residual_perp), 0,
              'nonvacuous finite negative-sign family retains full source')
        remainder = old.add(residual_perp, old.scale(-alpha_e, heavy_null_perp))
        equal(weighted(remainder, remainder), s.conjugate(alpha_e)*alpha_e*heavy_square,
              'actual finite heavy leakage decomposition')
        if 4*s.conjugate(alpha_e)*alpha_e*heavy_square < d_square+s.Rational(9, 4)*v:
            check(alpha_e != 0 and p < 0,
                  'nonvacuous conditional absorption certifies finite numerator')
            DETAILS['nonvacuous_finite_absorption_cases'] += 1
    check(all(any(m[a, b] != 0 for a in range(4) for b in range(4)) for m in chi),
          'complete four original spinor outputs retained')
    DETAILS['fixtures'] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest_path = here/'spectral_transport_sources.json'
    manifest = json.loads(manifest_path.read_text())
    helper_path = None
    for row in manifest['sources']:
        path = args.source_cache/row['commit']/row['path']
        data = path.read_bytes()
        check(len(data) == row['bytes'], 'immutable source byte count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA-256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == row['git_blob_sha1'], 'immutable source Git blob')
        if row['path'].endswith('/verify_transverse_heavy_residual.py'):
            helper_path = path
    if helper_path is None:
        raise RuntimeError('Missing pinned complete-fixture helpers')
    spec = importlib.util.spec_from_file_location('immutable_native_helpers', helper_path)
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    scalar_algebra()
    for n in [36, 39]:
        for value in [s.Rational(1, 2), s.Rational(2, 3), s.Rational(3, 4)]:
            for amplitude in [s.Integer(1), s.Integer(2)]:
                for phase in [s.Integer(0), s.Rational(1, 3)]:
                    fixture(old, n, value, amplitude, phase, s.Rational(-2, 3))
    for n in [36, 48]:
        for value in [s.Rational(1, 2), s.Rational(2, 3)]:
            fixture(old, n, value, value**(n//6), s.Rational(1, 5), s.Rational(-1, 2))
    check(not old.GROUPS and not old.DETAILS,
          'inherited test assertions not invoked or counted')
    check(DETAILS['semidefinite_fixtures'] == 4,
          'nonvacuous semidefinite Ward boundary coverage')
    check(DETAILS['nonreal_integrated_coefficients'] > 0,
          'nonvacuous full complex coefficient coverage')
    check(DETAILS['nonvacuous_finite_absorption_cases'] > 0,
          'conditional absorption has nonzero-coefficient finite cases')
    receipt = {
        'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
        'groups': dict(sorted(GROUPS.items())), 'details': dict(sorted(DETAILS.items())),
        'complete_fock_states_per_fixture': 4, 'complete_spinor_outputs_per_fixture': 4,
        'immutable_source_files': len(manifest['sources']),
        'python': sys.version.split()[0], 'sympy': s.__version__,
        'proof_sha256': hashlib.sha256((here/'spectral_transport_leakage.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_manifest_sha256': hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        'scope': 'Exact full native two-arc finite algebra and six immutable source audits. No original interacting gauge integral, all-cutoff residual bound, score increment, physical source/state removal, or Lean claim.'
    }
    encoded = json.dumps(receipt, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(encoded)
    print(encoded)


if __name__ == '__main__':
    main()
