#!/usr/bin/env python3
"""Exact complete-source checks of the new folded polarization estimates.

Only matrix-construction helpers are imported from the hash-pinned donor.
None of the donor's test groups or fixture runners is invoked.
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
        raise AssertionError((group, value))
    GROUPS[group] += 1


def equal(left, right, group):
    check(s.simplify(s.expand(left-right)) == 0, group)


def nonnegative(value, group):
    value = s.simplify(s.expand(value))
    check(value.is_real is True and value >= 0, group)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture(native, n, eigenvalues, amplitude, mode='opposite', commuting=False):
    t, h = n//3, s.Rational(n, 6)
    midpoint = s.Rational(n, 2)
    partition = sum(value**n for value in eigenvalues)
    second = native.U_PLUS
    if mode == 'same':
        second = native.U_MINUS
    elif mode == 'mixed':
        second = s.Rational(3, 5)*native.U_PLUS+s.I*s.Rational(4, 5)*native.U_MINUS
    mark = native.add(native.scale(amplitude, native.pair(native.U_MINUS, 0, 1)),
                      native.pair(second, 3, 2))
    gamma_mark = native.rows(native.GAMMA, mark)
    transfer = s.diag(*eigenvalues)

    def pieces(x, y, clock):
        return [s.simplify(eigenvalues[r]**(clock-2)*eigenvalues[q]**(n-clock-2)
                           *sum(s.conjugate(x[a][r, q])*y[a][r, q] for a in range(4))
                           /(n**3*partition))
                for r in range(4) for q in range(4)]

    def inner(x, y, clock):
        return s.simplify(sum(pieces(x, y, clock)))

    for a in range(4):
        check((mark[a].H-native.rows(native.ADJOINT, mark)[a]).applyfunc(s.simplify)
              == s.zeros(4), 'full native source adjunction before new estimates')
        check(native.PARITY*mark[a]*native.PARITY == -mark[a],
              'all complete sources have original odd fermion parity')
        check(mark[a] != s.zeros(4), 'all four native spinor outputs retained')

    if mode != 'mixed':
        parity = s.diag(1, s.I, s.I if mode == 'same' else -s.I, 1)
        check(parity**2 == native.PARITY and parity.H*parity == s.eye(4),
              'complete finite native spatial-parity square')
        check(parity*transfer == transfer*parity, 'complete transfer and native parity commute')
        for a in range(4):
            check(parity*mark[a]*parity.H == s.I*gamma_mark[a],
                  'full polarized fixture has exact i gamma0 source covariance')

    c2 = inner(mark, mark, t)
    c1 = inner(mark, gamma_mark, t)
    gp = s.simplify((inner(mark, mark, t-1)-inner(mark, mark, t+1))/2)
    derivative = s.simplify((inner(mark, gamma_mark, t+1)-inner(mark, gamma_mark, t-1))/2)
    middle = inner(mark, mark, midpoint)
    w = s.simplify(c2*gp+c1*derivative)
    gap = s.simplify(gp-abs(derivative))

    folded = []
    for one in range(4):
        for two in range(one, 4):
            r, q = ((one, two) if eigenvalues[one] >= eigenvalues[two]
                    else (two, one))
            vector = s.Matrix([mark[a][r, q] for a in range(4)])
            factor = (1 if r == q else 2)*(eigenvalues[r]*eigenvalues[q])**(midpoint-2)
            factor /= n**3*partition
            b = s.simplify(factor*(vector.H*vector)[0])
            a = (s.simplify(-factor*(vector.H*native.GAMMA*vector)[0])
                 if eigenvalues[r] != eigenvalues[q] else s.Integer(0))
            ratio = eigenvalues[r]/eigenvalues[q]
            omega = (ratio-ratio**-1)/2
            cosine = (ratio**h+ratio**(-h))/2
            sine = (ratio**h-ratio**(-h))/2
            folded.append((ratio, omega, cosine, sine, b, a))
    equal(sum(x[4]*x[2] for x in folded), c2, 'entire original ordinary trace and both arcs')
    equal(sum(x[5]*x[3] for x in folded), c1, 'entire original gamma trace and both arcs')
    equal(sum(x[4]*x[1]*x[3] for x in folded), gp, 'complete centered scalar slope normalization')
    equal(-sum(x[5]*x[1]*x[2] for x in folded), derivative,
          'complete centered signed slope with inherited minus convention')
    equal(sum(x[4] for x in folded), middle, 'same-period complete midpoint form')
    check(c2 > abs(c1), 'complete current remains strictly positive in both readers')

    slack = s.simplify(h*gp-c2+middle-abs(h*derivative+c1))
    exact_positive_sum = sum(x[4]*(1-(1+h*x[1])*x[0]**(-h)) for x in folded)
    nonnegative(slack-exact_positive_sum, 'strict centered interval retains complete positive slack')
    nonnegative(exact_positive_sum, 'new full thermal slack sum is nonnegative')
    nonnegative(h*gap-c2+abs(c1)+middle, 'original Ward minimum has midpoint lower bound')
    for ratio, omega, cosine, sine, b, a in folded:
        nonnegative(b-abs(a), 'complete folded native spinor cone')
        if b > 0 and ratio > 1:
            check(h*omega*cosine-sine > 0, 'strict lower scalar centered kernel')
            check(h*omega*sine-cosine+1-(h*omega*cosine-sine) > 0,
                  'strict upper scalar centered kernel')
        if b > 0 and ratio == 1:
            equal(omega, 0, 'zero energy retained with exact zero derivative multiplier')
            equal(a, 0, 'zero energy gamma coefficient cancels only by full adjunction')
            DETAILS['nonzero_zero_energy_coefficients'] += 1

    if commuting:
        equal(gp, 0, 'commuting fixture has exactly zero scalar slope')
        equal(slack, 0, 'commuting fixture retains weak centered boundary')
        DETAILS['commuting_fixtures'] += 1
    else:
        check(gp > 0 and w > 0, 'noncommuting diagnostic keeps strict scalar slope and W')
        check(exact_positive_sum > 0 and slack > 0,
              'strict native centered interval follows complete nonzero slope')
        check(h*gap-c2+abs(c1)+middle > 0, 'new strict midpoint lower bound')
        remaining = s.simplify(c2-abs(c1)-h*gap)
        check(remaining < 0 or c2*c2-c1*c1 > remaining**2,
              'new strict bound expressed entirely in original clock readers')
        if c2-abs(c1) >= middle:
            check(gap > 0, 'midpoint comparison supplies strict original Ward positivity')
            DETAILS['certified_positive_joint_slopes'] += 1
            if c2-abs(c1) == middle:
                DETAILS['equality_midpoint_premise_with_strict_joint_slope'] += 1

    local = s.Integer(0)
    thermal = s.Integer(0)
    weighted = []
    for ratio, omega, cosine, sine, b, a in folded:
        if b == 0 or ratio == 1:
            continue  # Exact zero derivative terms, retained above in c2 and midpoint.
        local += gp*(b*b-a*a)/b*omega*sine
        thermal += gp*a*a/b*omega/sine
        weighted.append((b*omega*sine, a*cosine/(b*sine), a, cosine/sine))
    variance = sum(weighted[i][0]*weighted[j][0]*(weighted[i][1]-weighted[j][1])**2
                   for i in range(len(weighted)) for j in range(i+1, len(weighted)))
    equal(gp*gp-derivative*derivative, local+variance-thermal,
          'exact complete two-history polarization variance with thermal subtraction')
    nonnegative(local, 'within-transition spin deficit is kept with correct sign')
    nonnegative(variance, 'full independent-history variance is nonnegative')
    nonnegative(thermal, 'finite-period thermal subtraction is nonnegative')
    nonnegative(gp*middle/h-thermal, 'complete thermal budget at original scalar slope scale')

    gp_pieces = [(u-v)/2 for u, v in zip(pieces(mark, mark, t-1),
                                        pieces(mark, mark, t+1))]
    derivative_pieces = [(u-v)/2 for u, v in zip(pieces(mark, gamma_mark, t+1),
                                                pieces(mark, gamma_mark, t-1))]
    independent = sum(gp_pieces[i]*gp_pieces[j]-derivative_pieces[i]*derivative_pieces[j]
                      for i in range(16) for j in range(16))
    equal(independent, local+variance-thermal,
          'all ordered original Ward determinant histories agree with complete variance')
    DETAILS['independent_ordered_history_pairs'] += 256

    if mode != 'mixed':
        equal(local, 0, 'native complete parity makes each intrinsic spin deficit zero')
        plus = sum(x[4]*x[1]*x[2] for x in folded if x[5] == x[4])
        minus = sum(x[4]*x[1]*x[2] for x in folded if x[5] == -x[4])
        reverse = sum(x[4]*x[1]*x[0]**(-h) for x in folded)
        equal(gap, 2*min(plus, minus)-reverse,
              'exact smaller full parity class minus complete reverse thermal cost')
        for sign in [-1, 1]:
            forward = sum(x[4]*x[1]*x[0]**h for x in folded if x[5] == -sign*x[4])
            backward = sum(x[4]*x[1]*x[0]**(-h) for x in folded if x[5] == sign*x[4])
            equal(gp+sign*derivative, forward-backward,
                  'both complete forward and reverse physical parity comparisons')
        same = sum(weighted[i][0]*weighted[j][0]*(weighted[i][3]-weighted[j][3])**2
                   for i in range(len(weighted)) for j in range(i+1, len(weighted))
                   if weighted[i][2]*weighted[j][2] > 0)
        opposite = sum(weighted[i][0]*weighted[j][0]*(weighted[i][3]+weighted[j][3])**2
                       for i in range(len(weighted)) for j in range(i+1, len(weighted))
                       if weighted[i][2]*weighted[j][2] < 0)
        equal(same+opposite, variance, 'all same and opposite parity history variances retained')
        equal(gp*gp-derivative*derivative, same+opposite-thermal,
              'complete native parity variance pays entire thermal cost')
        if mode == 'same':
            check(min(plus, minus) == 0 and w > 0 and gap < 0 and variance > 0,
                  'strict W and positive variance alone do not pay native polarization cost')
            DETAILS['single_sign_different_energy_diagnostics'] += 1
        DETAILS['full_parity_fixtures'] += 1
    else:
        check(local > 0, 'general complete mixed frame retains nonzero intrinsic term')
        DETAILS['complex_mixed_spinor_fixtures'] += 1

    DETAILS['fixtures'] += 1
    DETAILS['negative_joint_slopes' if gap < 0 else
            'positive_joint_slopes' if gap > 0 else 'zero_joint_slopes'] += 1
    if n % 2:
        DETAILS['odd_period_exact_midpoint_fixtures'] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest_path = here/'folded_polarization_sources.json'
    manifest = json.loads(manifest_path.read_text())
    for row in manifest['sources']:
        data = (args.source_cache/row['commit']/row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable source byte count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == row['git_blob_sha1'], 'immutable source Git blob')
    helper = next(row for row in manifest['sources'] if row['role'] == 'matrix_fixture_helpers_only')
    helper_path = args.source_cache/helper['commit']/helper['path']
    spec = importlib.util.spec_from_file_location('pinned_native_fixture_helpers', helper_path)
    native = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(native)
    for n in [36, 39, 48]:
        threshold = s.Rational(1, 2)**(n//3)
        for amplitude in [threshold/2, threshold, 2*threshold, s.sqrt(threshold), s.Integer(1)]:
            fixture(native, n, [s.Integer(1), s.Rational(1, 4), s.Rational(1, 4), s.Integer(1)], amplitude)
        fixture(native, n, [s.Integer(1), s.Rational(1, 4), s.Rational(1, 16), s.Integer(1)],
                s.Integer(1), mode='same')
        fixture(native, n, [s.Integer(1), s.Rational(1, 4), s.Rational(1, 16), s.Integer(1)],
                s.Integer(1), mode='mixed')
        fixture(native, n, [s.Integer(1), s.Integer(1), s.Rational(1, 4), s.Integer(1)],
                s.Rational(2, 3))
    fixture(native, 36, [s.Integer(1), s.Integer(1), s.Rational(1, 4), s.Rational(1, 4)],
            s.Integer(1), commuting=True)
    check(not native.GROUPS and not native.DETAILS,
          'no inherited verifier groups or fixture runners were invoked')
    for key in ['negative_joint_slopes', 'positive_joint_slopes', 'zero_joint_slopes',
                'certified_positive_joint_slopes', 'equality_midpoint_premise_with_strict_joint_slope',
                'nonzero_zero_energy_coefficients', 'single_sign_different_energy_diagnostics',
                'complex_mixed_spinor_fixtures', 'odd_period_exact_midpoint_fixtures']:
        check(DETAILS[key] > 0, 'new finite evidence covers '+key)
    receipt = {
        'status': 'PASS',
        'assertions': sum(GROUPS.values()),
        'assertion_groups': dict(sorted(GROUPS.items())),
        'fixture_details': dict(sorted(DETAILS.items())),
        'author': 'OpenAI ChatGPT GPT-6 Astra Pro /root/null_reader_algebra',
        'human_operator': '李博滔 / Li Botao',
        'scientific_input': manifest['scientific_input'],
        'proof_sha256': digest(here/'folded_polarization.md'),
        'verifier_sha256': digest(Path(__file__).resolve()),
        'source_manifest_sha256': digest(manifest_path),
        'python': sys.version.split()[0],
        'sympy': s.__version__,
        'scope': 'Exact finite full-source algebra and source integrity only; no physical gauge integration, uniform parity-class lower bound, Lean verification, or score credit.',
    }
    output = json.dumps(receipt, indent=2, ensure_ascii=False, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
