#!/usr/bin/env python3
"""Exact complete native-source checks for the two folded Ward readers.

Finite algebra only: no original Wilson gauge integral is evaluated. The
immutable helper module supplies matrices and source constructors, not tests.
All four Fock states, four outputs and ordered transfer pairs are retained.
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


def check(value, group):
    if value is not True and value != s.true:
        raise AssertionError(group)
    GROUPS[group] += 1


def equal(first, second, group):
    check(s.simplify(s.expand(first-second)) == 0, group)


def nonnegative(value, group):
    value = s.simplify(s.expand(value))
    check(value.is_real is True and value >= 0, group)


def scalar_checks():
    x = s.symbols('x', positive=True)
    h = s.symbols('h', positive=True)
    equal(s.diff(s.tanh(h*s.asinh(x)), x),
          h/(s.sqrt(1+x*x)*s.cosh(h*s.asinh(x))**2),
          'exact derivative of the complete parity covariance function')
    for n in [36, 39, 48]:
        scalar = x**(s.Rational(n, 2)-2)*(1-x*x)**2/4
        derivative = x**(s.Rational(n, 2)-3)*(1-x*x)*((n-4)-(n+4)*x*x)/8
        equal(s.diff(scalar, x), derivative, 'exact native midpoint magnetic derivative extremum')
        critical = s.sqrt(s.Rational(n-4, n+4))
        upper = s.Rational(1536, (n+4)**2)*s.Rational(n-4, n+4)**s.Rational(n-4, 4)
        equal(96*scalar.subs(x, critical), upper,
              'both complete original magnetic contact endpoints retained')
    equal(s.Rational(1536, 40**2)*s.Rational(32, 40)**8,
          s.Rational(1572864, 9765625), 'exact magnetic endpoint rational bound')


def fixture(donor, n, eigenvalues, amplitude, kind, mixed=False, zero_energy=False):
    gamma = donor.GAMMA
    adjunction = donor.ADJOINT
    t = n//3
    midpoint = s.Rational(n, 2)
    h = s.Rational(n, 6)
    partition = sum(value**n for value in eigenvalues)
    normalization = n**3*partition
    first = donor.pair(donor.U_MINUS, 0, 1)
    spinor = (s.Rational(3, 5)*donor.U_PLUS+s.I*s.Rational(4, 5)*donor.U_MINUS
              if mixed else donor.U_PLUS)
    current = donor.add(donor.scale(amplitude, first), donor.pair(spinor, 3, 2))
    if zero_energy:
        current = donor.add(current, donor.pair(donor.U_MINUS, 0, 2))

    def multiply(mark, coefficient):
        return [s.Matrix(4, 4, lambda r, q: coefficient(r, q)*mark[a][r, q])
                for a in range(4)]

    def derivative(mark):
        return multiply(mark, lambda r, q: (eigenvalues[r]/eigenvalues[q]
                                           -eigenvalues[q]/eigenvalues[r])/2)

    def pieces(left, right, clock):
        return [s.expand(eigenvalues[r]**(clock-2)
                         *eigenvalues[q]**(n-clock-2)
                         *sum(s.conjugate(left[a][r, q])*right[a][r, q] for a in range(4))
                         /normalization)
                for r in range(4) for q in range(4)]

    def inner(left, right, clock):
        return s.simplify(sum(pieces(left, right, clock)))

    def rows(matrix, mark):
        return donor.rows(matrix, mark)

    dcurrent = derivative(current)
    frequency = (eigenvalues[0]/eigenvalues[1]-eigenvalues[1]/eigenvalues[0])/2
    if kind == 'cancelled_heavy_difference':
        electric = donor.add(donor.scale(s.Rational(1, 2), current),
                             donor.scale(-s.Rational(3, 8)/frequency**2, rows(gamma, dcurrent)))
    elif kind == 'large_exact_null':
        electric = donor.add(donor.scale(s.Rational(11, 2), current),
                             donor.scale(-s.Rational(3, 8)/frequency**2, rows(gamma, dcurrent)))
    elif kind == 'positive_numerator':
        electric = donor.add(donor.scale(s.Rational(1, 2), current),
                             donor.scale(1/frequency**2, rows(gamma, dcurrent)))
    elif kind == 'zero_numerator':
        electric = donor.scale(s.Rational(1, 2), current)
    else:
        extra = donor.pair(s.I*donor.U_MINUS+s.Rational(2, 3)*donor.U_PLUS, 0, 1)
        extra = donor.add(extra, donor.pair(donor.U_PLUS-s.I*donor.U_MINUS, 0, 2))
        electric = donor.add(donor.scale(s.Rational(2, 5), current),
                             donor.scale(-s.Rational(1, 3)/frequency**2, rows(gamma, dcurrent)),
                             donor.scale(s.Rational(1, 7), extra))
    magnetic = donor.add(current, donor.scale(-1, electric))
    heavy = donor.add(derivative(electric), donor.scale(-1, derivative(magnetic)),
                      donor.scale(s.Rational(3, 4), rows(gamma, current)))
    gcurrent = rows(gamma, current)
    c2 = inner(current, current, t)
    c1 = inner(current, gcurrent, t)
    gp = s.simplify(-(inner(current, current, t+1)-inner(current, current, t-1))/2)
    dc1 = s.simplify((inner(current, gcurrent, t+1)-inner(current, gcurrent, t-1))/2)
    w = s.simplify(gp*c2+dc1*c1)
    check(c2 > abs(c1) and gp > 0 and w > 0, 'strict finite native current baseline')

    weighted = donor.add(donor.scale(gp, current), donor.scale(dc1, gcurrent))
    folded = donor.add(donor.scale(gp, current),
                       donor.scale(-dc1, multiply(gcurrent, lambda r, q:
                         (eigenvalues[r]**t-eigenvalues[q]**t)
                         /(eigenvalues[r]**t+eigenvalues[q]**t))))
    midpoint_folded = donor.add(
        donor.scale(gp, multiply(current, lambda r, q:
                       ((eigenvalues[r]/eigenvalues[q])**h
                        +(eigenvalues[q]/eigenvalues[r])**h)/2)),
        donor.scale(-dc1, multiply(gcurrent, lambda r, q:
                       ((eigenvalues[r]/eigenvalues[q])**h
                        -(eigenvalues[q]/eigenvalues[r])**h)/2)))

    for mark, sign, label in [(current, 1, 'original current'), (electric, 1, 'complete electric'),
                              (magnetic, 1, 'complete magnetic'), (dcurrent, -1, 'centered derivative'),
                              (heavy, -1, 'complete heavy difference'), (folded, 1, 'bounded folded reader'),
                              (midpoint_folded, 1, 'midpoint folded reader')]:
        for a in range(4):
            check((mark[a].H-sign*rows(adjunction, mark)[a]).applyfunc(s.simplify) == s.zeros(4),
                  'complete native coherent adjunction: '+label)
            check(donor.PARITY*mark[a]*donor.PARITY == -mark[a],
                  'all original odd Fock states retained: '+label)
    check(all(current[a] != s.zeros(4) for a in range(4)), 'every native output retained')

    c2_mid = inner(current, current, midpoint)
    harmonic = s.Integer(0)
    spectral_rows = []
    for one in range(4):
        for two in range(one, 4):
            r, q = (one, two) if eigenvalues[one] >= eigenvalues[two] else (two, one)
            vector = s.Matrix([current[a][r, q] for a in range(4)])
            norm = (vector.H*vector)[0]
            coefficient = (1 if r == q else 2)*(eigenvalues[r]*eigenvalues[q])**(midpoint-2)/normalization
            b = s.simplify(coefficient*norm)
            a = s.simplify(-coefficient*(vector.H*gamma*vector)[0])
            ratio = eigenvalues[r]/eigenvalues[q]
            cosine = (ratio**h+ratio**(-h))/2
            sine = (ratio**h-ratio**(-h))/2
            omega = (ratio-ratio**-1)/2
            if ratio == 1:
                a = s.Integer(0)
            harmonic += b/cosine
            if b != 0:
                spectral_rows.append((b*cosine, (a/b)*sine/cosine, (a/b)*omega, b, a, ratio))
    harmonic = s.simplify(harmonic)
    original_square = inner(folded, folded, t)
    midpoint_square = inner(midpoint_folded, midpoint_folded, midpoint)
    equal(original_square, (gp**2+dc1**2)*c2+2*gp*dc1*c1-dc1**2*harmonic,
          'exact bounded original-clock folded square')
    nonnegative(c2*harmonic-c2_mid**2, 'full harmonic current lower bound')
    nonnegative(harmonic-c2+h*gp, 'additional original-clock polarization lower bound')
    nonnegative((gp**2+dc1**2)*c2+2*gp*dc1*c1-dc1**2*c2_mid**2/c2-original_square,
                'explicit original-clock reader upper certificate')
    equal(midpoint_square,
          (gp**2+dc1**2)*inner(current, current, s.Rational(n, 6))/2
          +(gp**2-dc1**2)*c2_mid/2
          +gp*dc1*inner(current, gcurrent, s.Rational(n, 6)),
          'exact full midpoint reader norm including signed cross term')

    for reader, clock in [(folded, t), (midpoint_folded, midpoint)]:
        equal(inner(reader, current, clock), w, 'complex exact folded reader-current pairing')
        equal(inner(reader, rows(gamma, dcurrent), clock), 0,
              'complex exact folded derivative null pairing')
        nonnegative(inner(reader, reader, clock)*inner(current, current, clock)-w**2,
                    'strict folded reader norm from the original Wronskian')
        for source in [current, rows(gamma, dcurrent), rows(gamma, heavy), electric]:
            equal(s.re(inner(reader, source, clock)), s.re(inner(weighted, source, t)),
                  'complete real Ward pairing unchanged by folding')
            if clock == midpoint:
                equal(s.im(inner(reader, source, clock)), 0,
                      'equal-adjunction complete midpoint pairing is real')

    derivative_square = inner(dcurrent, dcurrent, t)
    stencil = (inner(current, current, t+2)+inner(current, current, t-2)-2*c2)/4
    equal(derivative_square, stencil, 'original-clock complete derivative stencil')
    equal(inner(current, dcurrent, t), -gp, 'ordinary source derivative reader')
    equal(inner(gcurrent, dcurrent, t), dc1, 'temporal source derivative reader')
    gram = s.Matrix([[c2, c1, -gp], [c1, c2, dc1], [-gp, dc1, derivative_square]])
    ellipse = (c2*c2-c1*c1)*(c2*derivative_square-gp*gp)-(c2*dc1+c1*gp)**2
    equal(ellipse, c2*gram.det(), 'full three-reader determinant ellipse')
    nonnegative(ellipse, 'full original-clock three-reader ellipse is nonnegative')
    if 4*derivative_square*(c2+abs(c1)) < 8*gp**2:
        check(gp > abs(dc1), 'original-clock sufficient strict slope comparison')
        DETAILS['original_clock_slope_premise_passes'] += 1

    transfer = s.diag(*eigenvalues)
    padded_derivative = [(transfer**2*mark-mark*transfer**2)/2 for mark in current]
    for clock in [t, midpoint]:
        complete = sum(eigenvalues[r]**(clock-4)*eigenvalues[q]**(n-clock-4)
                       *sum(s.conjugate(padded_derivative[a][r, q])*padded_derivative[a][r, q]
                            for a in range(4))
                       for r in range(4) for q in range(4))/normalization
        equal(complete, inner(dcurrent, dcurrent, clock),
              'actual four-step centered mark with common positive padding')
    for a in range(4):
        padded = transfer*current[a]*transfer
        first = transfer**(s.Rational(n, 12)-2)*padded*transfer**(s.Rational(5*n, 12)-2)
        second = transfer**(s.Rational(5*n, 12)-2)*padded*transfer**(s.Rational(n, 12)-2)
        gamma_padded = transfer*gcurrent[a]*transfer
        gamma_first = transfer**(s.Rational(n, 12)-2)*gamma_padded*transfer**(s.Rational(5*n, 12)-2)
        gamma_second = transfer**(s.Rational(5*n, 12)-2)*gamma_padded*transfer**(s.Rational(n, 12)-2)
        expression = (gp*(first+second)+dc1*(gamma_first-gamma_second))/2
        direct = transfer**(s.Rational(n, 4)-1)*midpoint_folded[a]*transfer**(s.Rational(n, 4)-1)
        check((expression-direct).applyfunc(s.simplify) == s.zeros(4),
              'complete folded vector uses only positive transfer powers')

    p = s.re(gp*inner(dcurrent, rows(gamma, electric), t)+dc1*inner(dcurrent, electric, t))
    equal(s.re(inner(weighted, rows(gamma, heavy), t)), 2*p+s.Rational(3, 4)*w,
          'unchanged full signed heavy difference identity')
    dc2_pieces = pieces(current, dcurrent, t)
    dc1_pieces = pieces(gcurrent, dcurrent, t)
    electric_pieces = pieces(dcurrent, electric, t)
    gamma_electric_pieces = pieces(dcurrent, rows(gamma, electric), t)
    independent = sum(-dc2_pieces[i]*s.re(gamma_electric_pieces[j])
                      +dc1_pieces[i]*s.re(electric_pieces[j])
                      for i in range(16) for j in range(16))
    equal(independent, p, 'both complete independent original Ward histories')
    DETAILS['independent_ordered_ward_history_pairs'] += 256

    for reader, clock, label in [(folded, t, 'original_clock'), (midpoint_folded, midpoint, 'midpoint')]:
        reader_square = inner(reader, reader, clock)
        dsquare = inner(dcurrent, dcurrent, clock)
        hsquare = inner(heavy, heavy, clock)
        mixed_pair = inner(dcurrent, heavy, clock)
        ward_pair = inner(reader, rows(gamma, heavy), clock)
        quotient = s.simplify(hsquare-abs(mixed_pair)**2/dsquare)
        nonnegative(quotient, 'complete complex residual Gram determinant '+label)
        nonnegative(reader_square*quotient-abs(ward_pair)**2,
                    'unconditional complete folded three-vector Gram bound '+label)
        equal(s.re(ward_pair), 2*p+s.Rational(3, 4)*w,
              'original signed numerator from the complete folded pairing '+label)
        if reader_square*quotient < s.Rational(9, 16)*w*w:
            check(p < 0, 'strict negative numerator follows from the full folded Gram '+label)
            DETAILS[label+'_strict_sign_certificates'] += 1
            if gp < abs(dc1):
                DETAILS[label+'_strict_certificates_with_indefinite_Ward_matrix'] += 1
        if s.im(ward_pair) != 0:
            DETAILS[label+'_nonreal_folded_heavy_pairings'] += 1
        if s.im(mixed_pair) != 0:
            DETAILS[label+'_nonreal_residual_Gram_cross_terms'] += 1
        if kind == 'large_exact_null' and not mixed and not zero_energy:
            equal(quotient, 0, 'full Gram retains exact cancellation of a large derivative source')
            check(hsquare > s.Rational(9, 16)*w*w/reader_square,
                  'full Gram succeeds where the whole residual norm is too large')
            DETAILS['large_exact_null_demonstrations'] += 1

    if not mixed:
        for row in spectral_rows:
            check(row[5] == 1 or abs(row[4]) == row[3],
                  'complete unaggregated parity-resolved transition')
        variance = sum(spectral_rows[i][0]*spectral_rows[j][0]
                       *(spectral_rows[i][1]-spectral_rows[j][1])**2
                       for i in range(len(spectral_rows)) for j in range(i+1, len(spectral_rows)))
        covariance = sum(spectral_rows[i][0]*spectral_rows[j][0]
                         *(spectral_rows[i][1]-spectral_rows[j][1])
                         *(spectral_rows[i][2]-spectral_rows[j][2])
                         for i in range(len(spectral_rows)) for j in range(i+1, len(spectral_rows)))
        equal(variance, c2*c2-c1*c1-c2*harmonic,
              'complete original-clock parity polarization variance')
        equal(covariance, w, 'complete original Wronskian is the signed covariance')
        nonnegative(h*w-variance, 'proved complete current-relative variance bound')
        equal(c2*original_square-w*w, dc1*dc1*variance,
              'exact current-relative folded reader norm identity')
        nonnegative(w*(w+h*dc1**2)/c2-original_square,
                    'proved original-current relative folded reader upper bound')
        residual = inner(heavy, heavy, t)-abs(inner(dcurrent, heavy, t))**2/derivative_square
        if residual < s.Rational(9, 16)*c2*w/(w+h*dc1**2):
            check(p < 0, 'strict numerator from the original-current relative criterion')
            DETAILS['native_relative_sign_certificates'] += 1
        DETAILS['parity_resolved_fixtures'] += 1
    else:
        DETAILS['general_complex_spinor_fixtures'] += 1

    gap = gp-abs(dc1)
    DETAILS['indefinite_Ward_matrices' if gap < 0 else
            'semidefinite_Ward_matrices' if gap == 0 else 'positive_Ward_matrices'] += 1
    DETAILS['negative_numerators' if p < 0 else 'positive_numerators' if p > 0 else 'zero_numerators'] += 1
    DETAILS['fixtures'] += 1
    if n % 2:
        DETAILS['odd_period_auxiliary_midpoints'] += 1
    if zero_energy:
        DETAILS['retained_nonzero_zero_energy_sources'] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest_path = here/'midpoint_folded_ward_sources.json'
    manifest = json.loads(manifest_path.read_text())
    for row in manifest['sources']:
        data = (args.source_cache/row['commit']/row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable source byte count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == row['git_blob_sha1'],
              'immutable source Git blob')
    helper = next(row for row in manifest['sources'] if row.get('helper_module'))
    helper_path = args.source_cache/helper['commit']/helper['path']
    specification = importlib.util.spec_from_file_location('pinned_native_matrix_helpers', helper_path)
    donor = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(donor)
    check(not donor.GROUPS and not donor.DETAILS, 'no inherited scientific tests executed')
    scalar_checks()
    for n in [36, 39, 48]:
        eigenvalues = [s.Integer(1), s.Rational(1, 16), s.Rational(1, 16), s.Integer(1)]
        threshold = s.Rational(1, 16)**s.Rational(n, 6)
        for amplitude in [threshold/2, threshold, 2*threshold, s.Integer(1)]:
            fixture(donor, n, eigenvalues, amplitude, 'cancelled_heavy_difference')
        fixture(donor, n, eigenvalues, threshold/2, 'large_exact_null')
        fixture(donor, n, eigenvalues, threshold/2, 'positive_numerator')
        fixture(donor, n, eigenvalues, s.Integer(1), 'zero_numerator')
        fixture(donor, n, [s.Integer(1), s.Rational(1, 16), s.Rational(1, 256), s.Integer(1)],
                s.Rational(1, 3), 'complex_mixed_residual', mixed=True)
        fixture(donor, n, [s.Integer(1), s.Rational(1, 16), s.Integer(1), s.Rational(1, 16)],
                s.Rational(2, 3), 'complex_mixed_residual', zero_energy=True)
    for key in ['indefinite_Ward_matrices', 'positive_Ward_matrices', 'semidefinite_Ward_matrices',
                'negative_numerators', 'positive_numerators', 'zero_numerators',
                'original_clock_strict_certificates_with_indefinite_Ward_matrix',
                'midpoint_strict_certificates_with_indefinite_Ward_matrix',
                'original_clock_nonreal_folded_heavy_pairings', 'original_clock_nonreal_residual_Gram_cross_terms',
                'native_relative_sign_certificates', 'large_exact_null_demonstrations',
                'retained_nonzero_zero_energy_sources', 'odd_period_auxiliary_midpoints']:
        check(DETAILS[key] > 0, 'nonvacuous full-source diagnostic: '+key)
    check(not donor.GROUPS and not donor.DETAILS, 'no donor test counts imported')
    receipt = {
        'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
        'groups': dict(sorted(GROUPS.items())), 'details': dict(sorted(DETAILS.items())),
        'complete_fock_states_per_fixture': 4, 'complete_native_spinor_outputs_per_fixture': 4,
        'immutable_source_files': len(manifest['sources']),
        'python': sys.version.split()[0], 'sympy': s.__version__,
        'proof_sha256': hashlib.sha256((here/'midpoint_folded_ward_bound.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_manifest_sha256': hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        'scope': 'Exact complete native finite-source folds, full complex Gram bounds, original-current relative reader covariance, independent histories, positive-power padding and absolute magnetic extremum. No interacting gauge integral, physical residual smallness, score increment or Lean verification.'
    }
    output = json.dumps(receipt, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output)


if __name__ == '__main__':
    main()
