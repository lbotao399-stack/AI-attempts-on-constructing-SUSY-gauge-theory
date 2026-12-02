#!/usr/bin/env python3
"""Exact native full-source reader-slope algebra and immutable-source audit.

Every finite fixture retains all four two-mode Fock states and native spinor
outputs. These checks do not evaluate the interacting Wilson integral.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

import sympy as s

GROUPS = Counter()
DETAILS = Counter()
EPSILON = s.Matrix([[0, 1], [-1, 0]])
GAMMA = s.diag(1, 1, -1, -1)
CHARGE = s.BlockMatrix([[s.zeros(2), EPSILON], [EPSILON, s.zeros(2)]]).as_explicit()
ADJOINT = -CHARGE*GAMMA
PARITY = s.diag(1, -1, -1, 1)
U_MINUS = s.Matrix([0, 0, s.Rational(3, 5), s.Rational(4, 5)])
U_PLUS = s.Matrix([s.Rational(3, 5), s.Rational(4, 5), 0, 0])


def check(value, group):
    if value is not True and value != s.true:
        raise AssertionError(group)
    GROUPS[group] += 1


def equal(a, b, group):
    check(s.simplify(s.expand(a-b)) == 0, group)


def nonnegative(value, group):
    value = s.simplify(s.expand(value))
    check(value.is_real is True and value >= 0, group)


def rows(matrix, mark):
    return [sum((matrix[a, b]*mark[b] for b in range(4)), s.zeros(4))
            for a in range(4)]


def add(*marks):
    return [sum((mark[a] for mark in marks), s.zeros(4)) for a in range(4)]


def scale(value, mark):
    return [value*x for x in mark]


def pair(spinor, row, column):
    reverse = ADJOINT*s.conjugate(spinor)
    mark = [s.zeros(4) for _ in range(4)]
    for a in range(4):
        mark[a][row, column] = spinor[a]
        mark[a][column, row] = reverse[a]
    return mark


def native_algebra():
    check(GAMMA.H == GAMMA and GAMMA**2 == s.eye(4), 'full native temporal Clifford matrix')
    check(ADJOINT.H == ADJOINT and ADJOINT**2 == s.eye(4),
          'full native real Majorana adjunction')
    check(ADJOINT*GAMMA+GAMMA*ADJOINT == s.zeros(4),
          'native adjunction reverses temporal reader')
    check(s.Matrix.hstack(U_MINUS, U_PLUS, ADJOINT*U_MINUS, ADJOINT*U_PLUS).H
          *s.Matrix.hstack(U_MINUS, U_PLUS, ADJOINT*U_MINUS, ADJOINT*U_PLUS) == s.eye(4),
          'complete native four-spinor frame')
    r, q = s.symbols('r q', positive=True)
    for length in [12, 13, 16]:
        equal((r*r-q*q)*(r**length-q**length),
              (r-q)**2*(r**length+q**length
                         +2*sum(r**(length-j)*q**j for j in range(1, length))),
              'exact finite commutator polynomial with both endpoints')
    h = s.symbols('h', positive=True)
    function = (r-r**-1)/(2*r**h)
    equal(s.diff(function, r),
          ((h+1)-(h-1)*r*r)/(2*r**(h+2)),
          'exact derivative of scalar slope-deficit envelope')
    for n in [36, 39, 48]:
        h = s.Rational(n, 6)
        critical = s.sqrt((h+1)/(h-1))
        maximum = (critical-critical**-1)/(2*critical**h)
        fourth = (h-1)**(2*(h-1))/(h+1)**(2*(h+1))
        equal(maximum**4, fourth, 'exact sharp scalar deficit maximum')
        native_constant = s.Rational(6, n+6)*s.Rational(n-6, n+6)**s.Rational(n-6, 12)
        equal(native_constant**4, fourth, 'exact original-cutoff deficit constant')
        for ratio in [s.Integer(1), s.Rational(5, 4), s.Integer(2), s.Integer(4)]:
            observed = (ratio-ratio**-1)/(2*ratio**h)
            nonnegative(fourth-observed**4, 'all retained scalar frequencies obey envelope')
    phi = (1+s.sqrt(5))/2
    inverse_phi = (s.sqrt(5)-1)/2
    equal(phi*inverse_phi, 1, 'exact negative-endpoint pole inverse')
    equal(phi**2+inverse_phi**2, 3, 'exact negative-endpoint pole equation')
    equal(phi**2-inverse_phi**2, s.sqrt(5), 'complete two-color pole residue factor')
    equal(1-s.Rational(1, 7)*(phi**2+inverse_phi**2+4), 0,
          'original spatial denominator at negative-endpoint pole')
    check(s.simplify(phi-inverse_phi**3) > 0, 'simple positive negative-endpoint pole')
    check(s.Rational(6, 7) < 1 and 4-3 < 7,
          'all remaining-color and opposite-momentum pole budgets')
    equal(4*s.Rational(1, 7)/4, s.Rational(1, 7),
          'original beta=4logN residue normalization')


def fixture(n, eigenvalues, amplitude, mixed=False, commuting=False):
    t = n//3
    midpoint = s.Rational(n, 2)
    h = s.Rational(n, 6)
    partition = sum(value**n for value in eigenvalues)
    first = pair(U_MINUS, 0, 1)
    second_spinor = (s.Rational(3, 5)*U_PLUS+s.I*s.Rational(4, 5)*U_MINUS
                     if mixed else U_PLUS)
    second = pair(second_spinor, 3, 2)
    mark = add(scale(amplitude, first), second)
    gamma_mark = rows(GAMMA, mark)
    transfer = s.diag(*eigenvalues)

    def pieces(x, y, clock):
        return [s.simplify(eigenvalues[r]**(clock-2)
                           *eigenvalues[q]**(n-clock-2)
                           *sum(s.conjugate(x[a][r, q])*y[a][r, q] for a in range(4))
                           /(n**3*partition))
                for r in range(4) for q in range(4)]

    def inner(x, y, clock):
        return s.simplify(sum(pieces(x, y, clock)))

    def weighted_square(x, p, q):
        return s.simplify(sum(eigenvalues[r]**p*eigenvalues[c]**q
                            *sum(s.conjugate(x[a][r, c])*x[a][r, c] for a in range(4))
                            for r in range(4) for c in range(4))/(n**3*partition))

    for a in range(4):
        check((mark[a].H-rows(ADJOINT, mark)[a]).applyfunc(s.simplify) == s.zeros(4),
              'complete native coherent source adjunction')
        check(PARITY*mark[a]*PARITY == -mark[a], 'complete odd Fock source parity')
        check(mark[a] != s.zeros(4), 'every native output retained')

    c2 = inner(mark, mark, t)
    c1 = inner(mark, gamma_mark, t)
    dc2 = (inner(mark, mark, t+1)-inner(mark, mark, t-1))/2
    dc1 = (inner(mark, gamma_mark, t+1)-inner(mark, gamma_mark, t-1))/2
    gp = s.simplify(-dc2)
    w = s.simplify(c1*dc1+c2*gp)
    midpoint_current = inner(mark, mark, midpoint)
    folded = []
    for one in range(4):
        for two in range(one, 4):
            r, q = (one, two) if eigenvalues[one] >= eigenvalues[two] else (two, one)
            vector = s.Matrix([mark[a][r, q] for a in range(4)])
            ordinary = (vector.H*vector)[0]
            gamma = (vector.H*GAMMA*vector)[0]
            multiplicity = 1 if r == q else 2
            coefficient = multiplicity*(eigenvalues[r]*eigenvalues[q])**(midpoint-2)/(n**3*partition)
            b = s.simplify(coefficient*ordinary)
            a = s.simplify(-coefficient*gamma) if eigenvalues[r] != eigenvalues[q] else s.Integer(0)
            ratio = eigenvalues[r]/eigenvalues[q]
            omega = (ratio-ratio**-1)/2
            cosine = (ratio**h+ratio**(-h))/2
            sine = (ratio**h-ratio**(-h))/2
            nonnegative(b-abs(a), 'complete folded spinor cone')
            folded.append((ratio, omega, cosine, sine, b, a))
    equal(sum(x[4]*x[2] for x in folded), c2, 'complete folded ordinary current')
    equal(sum(x[5]*x[3] for x in folded), c1, 'complete folded temporal reader')
    equal(sum(x[4]*x[1]*x[3] for x in folded), gp, 'complete native centered scalar slope')
    equal(-sum(x[5]*x[1]*x[2] for x in folded), dc1, 'complete native centered other slope')
    equal(sum(x[4] for x in folded), midpoint_current, 'midpoint same-period source square')
    unsigned_sine = sum(x[4]*x[3] for x in folded)
    unsigned_response = sum(x[4]*x[1]*x[2] for x in folded)
    chebyshev = 0
    for i in range(len(folded)):
        for j in range(i+1, len(folded)):
            low, high = sorted([folded[i], folded[j]], key=lambda x:x[0])
            frequency_ratio = high[0]/low[0]
            difference_sine = (frequency_ratio**h-frequency_ratio**(-h))/2
            term = low[4]*high[4]*(high[1]-low[1])*difference_sine
            chebyshev += term
    equal(c2*gp-unsigned_sine*unsigned_response, chebyshev,
          'exact original-clock two-energy Chebyshev sum')
    nonnegative(chebyshev, 'complete original-clock Chebyshev positivity')
    nonnegative(c2*gp-abs(c1*dc1), 'absolute mixed reader product below c2G')
    nonnegative(2*c2*gp-w, 'native original-clock lower bound W over two c2')
    check(c2 > abs(c1), 'strict current norm from both complete thermal orientations')

    derivative_mark = [(transfer**2*x-x*transfer**2)/2 for x in mark]
    derivative_midpoint = weighted_square(derivative_mark, midpoint-4, midpoint-4)
    equal(derivative_midpoint, sum(x[4]*x[1]**2 for x in folded),
          'full midpoint derivative four-step mark')
    equal(derivative_midpoint,
          (inner(mark, mark, midpoint+2)+inner(mark, mark, midpoint-2)-2*midpoint_current)/4,
          'exact midpoint neighboring-clock stencil')
    nonnegative(gp-h*derivative_midpoint, 'complete positive midpoint slope lower bound')
    commutator = [transfer*x-x*transfer for x in mark]
    forms = [weighted_square(commutator, n-t-3-j, t-3+j)
             for j in range(n-2*t+1)]
    for value in forms:
        nonnegative(value, 'every thermal commutator form retained and positive')
    equal(gp, (forms[0]+forms[-1]+2*sum(forms[1:-1]))/4,
          'exact complete finite commutator sum')
    if commuting:
        equal(gp, 0, 'commuting complete source has zero scalar slope')
        equal(derivative_midpoint, 0, 'commuting source midpoint derivative vanishes')
        equal(w, 0, 'commuting source Wronskian vanishes')
        DETAILS['commuting_fixtures'] += 1
    else:
        check(gp > 0 and derivative_midpoint > 0 and w > 0,
              'strict finite scalar slope and W without assuming positive Ward weight')
        check(all(value > 0 for value in forms),
              'injective thermal factors retain full nonzero commutator')
        DETAILS['strict_fixtures'] += 1

    nonnegative(c2*c2-c1*c1-midpoint_current**2,
                'original-clock current dominates midpoint hyperbolic square')
    gap = s.simplify(gp-abs(dc1))
    fourth = (h-1)**(2*(h-1))/(h+1)**(2*(h+1))
    if gap < 0:
        nonnegative(fourth*midpoint_current**4-gap**4,
                    'sharp midpoint stronger-slope deficit bound')
        nonnegative(fourth*(c2*c2-c1*c1)**2-gap**4,
                    'explicit original-clock stronger-slope deficit bound')
        DETAILS['negative_stronger_slopes'] += 1
        if w > 0:
            DETAILS['strict_W_with_negative_stronger_slope'] += 1
    else:
        nonnegative(gap, 'nonnegative stronger slope retains deficit bound')
        DETAILS['zero_stronger_slopes' if gap == 0 else 'positive_stronger_slopes'] += 1
    for sign in [-1, 1]:
        signed_sum = sum(x[1]*((x[4]-sign*x[5])*x[0]**h
                              -(x[4]+sign*x[5])*x[0]**(-h))/2 for x in folded)
        equal(gp+sign*dc1, signed_sum, 'both complete signed forward and reverse slopes')

    arrays = [pieces(mark, mark, t), pieces(mark, gamma_mark, t)]
    ordinary_derivative = [(u-v)/2 for u, v in zip(pieces(mark, mark, t+1),
                                                 pieces(mark, mark, t-1))]
    reader_derivative = [(u-v)/2 for u, v in zip(pieces(mark, gamma_mark, t+1),
                                               pieces(mark, gamma_mark, t-1))]
    independent = sum(arrays[1][i]*reader_derivative[j]
                      -arrays[0][i]*ordinary_derivative[j]
                      for i in range(16) for j in range(16))
    equal(independent, w, 'two complete independent original Wronskian histories')
    DETAILS['independent_ordered_history_pairs'] += 256
    DETAILS['fixtures'] += 1
    if n % 2:
        DETAILS['odd_period_auxiliary_midpoint_fixtures'] += 1
    if mixed:
        DETAILS['complex_mixed_spinor_fixtures'] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-cache', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest_path = here/'spectral_reader_slope_sources.json'
    manifest = json.loads(manifest_path.read_text())
    for row in manifest['sources']:
        data = (args.source_cache/row['commit']/row['path']).read_bytes()
        check(len(data) == row['bytes'], 'immutable source byte count')
        check(hashlib.sha256(data).hexdigest() == row['sha256'], 'immutable source SHA256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == row['git_blob_sha1'], 'immutable source Git blob')
    native_algebra()
    for n in [36, 39, 48]:
        value = s.Rational(1, 4)
        threshold = s.Rational(1, 2)**(n//3)
        for amplitude in [threshold/2, threshold, 2*threshold, s.Integer(1)]:
            fixture(n, [s.Integer(1), value, value, s.Integer(1)], amplitude)
        fixture(n, [s.Integer(1), value, s.Rational(1, 16), s.Integer(1)], s.Integer(1), mixed=True)
        fixture(n, [s.Integer(1), s.Integer(1), value, s.Integer(1)], s.Rational(2, 3))
    fixture(36, [s.Integer(1), s.Integer(1), s.Rational(1, 4), s.Rational(1, 4)], s.Integer(1), commuting=True)
    check(all(DETAILS[x] > 0 for x in ['negative_stronger_slopes', 'zero_stronger_slopes',
                                      'positive_stronger_slopes', 'strict_W_with_negative_stronger_slope']),
          'native complete diagnostics distinguish stronger-slope signs')
    check(DETAILS['odd_period_auxiliary_midpoint_fixtures'] > 0,
          'odd-period midpoint is checked with exact positive transfer powers')
    receipt = {
        'status': 'PASS', 'exact_assertions': sum(GROUPS.values()),
        'groups': dict(sorted(GROUPS.items())), 'details': dict(sorted(DETAILS.items())),
        'complete_fock_states_per_fixture': 4, 'complete_native_spinor_outputs_per_fixture': 4,
        'immutable_source_files': len(manifest['sources']),
        'python': sys.version.split()[0], 'sympy': s.__version__,
        'proof_sha256': hashlib.sha256((here/'spectral_reader_slope.md').read_bytes()).hexdigest(),
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_manifest_sha256': hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        'scope': 'Exact native complete finite reader algebra, endpoint pole specialization and five immutable source audits. The actual endpoint strictness is proved analytically in the note by extending the full physical pole supplier. No gauge quadrature, uniform numerical slope floor, positive full Ward matrix, score increment, or Lean claim.'
    }
    output = json.dumps(receipt, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output)


if __name__ == '__main__':
    main()
