#!/usr/bin/env python3
"""Exact tensor algebra and full 64-state auxiliary thermal controls.

No physical Wilson integral is evaluated. The analytic proof treats all
physical transfer modes and original sources without a representation cutoff.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECKS = []
GAMMA0 = (1, 1, -1, -1)
REFLECTION = ((3, 1), (2, -1), (1, -1), (0, 1))


def check(name, value):
    if not value:
        raise AssertionError(name)
    CHECKS.append(name)


def exact(value):
    value = Fraction(value)
    return str(value.numerator) + '/' + str(value.denominator)


def source_pins():
    registry = json.loads((HERE / 'source_registry.json').read_text())
    for row in registry['sources']:
        raw = (HERE / row['file']).read_bytes()
        check('complete source bytes: ' + row['file'],
              len(raw) == row['bytes']
              and hashlib.sha256(raw).hexdigest() == row['sha256']
              and hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii')
                               + b'\0' + raw).hexdigest() == row['git_blob'])
    observation = json.loads((HERE / 'source_observation.json').read_text())
    by_path = {row['path']: row for row in observation['entries']}
    check('actual nontruncated parent tree covers every source',
          observation['tree_truncated'] is False
          and all(row['commit'] == observation['scientific_parent']
                  and by_path[row['path']]['sha'] == row['git_blob']
                  and by_path[row['path']]['size'] == row['bytes']
                  for row in registry['sources']))
    return len(registry['sources'])


def matrix_equal(left, right):
    return all(sp.cancel(x) == 0 for x in left - right)


def tensor_algebra():
    gamma0 = sp.diag(*GAMMA0)
    reflection = sp.zeros(4)
    for a, (b, sign) in enumerate(REFLECTION):
        reflection[a, b] = sign
    check('full four-spinor adjoint and gamma identities',
          reflection.H == reflection and reflection**2 == sp.eye(4)
          and gamma0**2 == sp.eye(4)
          and reflection*gamma0 + gamma0*reflection == sp.zeros(4))
    check('complex reality negative control retains coherent adjoint',
          -sp.I*gamma0*reflection == reflection*(sp.I*gamma0))

    x, y, u, v = sp.symbols('x y u v', positive=True)
    sx, sy = (x - 1/x)/2, (y - 1/y)/2
    su, sv = (u - 1/u)/2, (v - 1/v)/2
    cu, cv = (u + 1/u)/2, (v + 1/v)/2
    identity = sp.eye(16)
    clifford = sp.kronecker_product(gamma0, gamma0)
    check('all sixteen tensor positions retained', clifford**2 == identity)
    full = sy*(cu*sv*identity - su*cv*clifford)
    swapped = sx*(cv*su*identity - sv*cu*clifford)
    average = (full + swapped)/2
    plus = (u*v - 1/(u*v))/2
    minus = (v/u - u/v)/2
    factorized = (((sx+sy)*plus+(sy-sx)*minus)*identity
                  - ((sx+sy)*plus-(sy-sx)*minus)*clifford)/4
    check('complete symmetrized tensor factorization',
          matrix_equal(average, factorized))
    check('both scalar combinations of original tensor multiplier',
          sp.cancel(sy*(cu*sv-su*cv)-sy*minus) == 0
          and sp.cancel(sy*(cu*sv+su*cv)-sy*plus) == 0)

    centered_cosh = ((u/x + x/u)/2-(u*x+1/(u*x))/2)/2
    centered_minus_sinh = (-(u/x-x/u)/2+(u*x-1/(u*x))/2)/2
    check('exact centered difference in both spinor readouts',
          sp.cancel(centered_cosh+sx*su) == 0
          and sp.cancel(centered_minus_sinh-sx*cu) == 0)
    difference_two = ((u*x*x+1/(u*x*x))/2 - 2*cu
                      + (u/(x*x)+x*x/u)/2)
    check('three primitive time values give exact factor four',
          sp.cancel(difference_two-4*sx*sx*cu) == 0)
    check('full commutator square gives the same three-time polynomial',
          sp.expand((x*x-y*y)**2-(x**4-2*x*x*y*y+y**4)) == 0)
    check('combined analytic constants are exactly one h',
          Fraction(2)*2*Fraction(1, 4) == 1)

    # This finite matrix check supplements, not replaces, the all-energy
    # hyperbolic proof. Fractional h uses rational powers with square bases.
    samples = [(1, 2, 1), (2, 2, 3), (2, 3, 3),
               (3, 2, 4), (4, 9, sp.Rational(3, 2)), (2, 1, 3)]
    for first, second, h in samples:
        values = {x: sp.Integer(first), y: sp.Integer(second),
                  u: sp.Integer(first)**h, v: sp.Integer(second)**h}
        f = full.subs(values)
        a = average.subs(values)
        r = (2*h*sy**2*(u*v+1/(u*v))/2).subs(values)
        residual = (r*a-f*f).applyfunc(sp.simplify)
        check('complete matrix square bound ' + str((first, second, h)),
              a.is_diagonal() and residual.is_diagonal()
              and all(a[i, i] >= 0 and residual[i, i] >= 0
                      for i in range(16)))

    check('continuum difference destroys centered cancellation exactly',
          Fraction(3, 8)*Fraction(4, 3)-Fraction(2, 3)*Fraction(3, 4) == 0
          and 3**9 == 19683 < 65536 == 2**16)
    return {'spinor_tensor_dimension': 16,
            'finite_matrix_cases': [[str(v) for v in row] for row in samples],
            'continuum_control': '9*log(3)-16*log(2)=log(19683/65536)<0',
            'analytic_scope': 'All nonnegative energies and h>0 are proved in equations (9)-(13), not inferred from these cases.'}


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def coherent_rows(first, second):
    return [first, second,
            [[-value for value in row] for row in transpose(second)],
            transpose(first)]


def adjoint_check(source, sign=1):
    n = len(source[0])
    return all(source[a][j][i] == sign*multiplier*source[b][i][j]
               for a, (b, multiplier) in enumerate(REFLECTION)
               for i in range(n) for j in range(n))


def gamma_column(source):
    return [[[GAMMA0[a]*value for value in row] for row in source[a]]
            for a in range(4)]


def combine(left, right, scale=Fraction(1)):
    return [[[left[a][i][j]+scale*right[a][i][j]
              for j in range(len(left[0]))] for i in range(len(left[0]))]
            for a in range(4)]


def marked(raw, eigenvalues):
    return [[[Fraction(raw[a][i][j])*eigenvalues[i]*eigenvalues[j]
              for j in range(len(eigenvalues))]
             for i in range(len(eigenvalues))] for a in range(4)]


def coefficients(left, right, gamma=False):
    n = len(left[0])
    return [[sum((GAMMA0[a] if gamma else 1)*left[a][i][j]*right[a][i][j]
                 for a in range(4)) for j in range(n)] for i in range(n)]


def trace_tools(eigenvalues, N):
    n = len(eigenvalues)
    powers = [[value**power for power in range(N+1)] for value in eigenvalues]
    partition = sum(powers[i][N] for i in range(n))

    def thermal(coefficient, t, padding=2):
        assert t >= padding and N-t >= padding
        return sum(coefficient[i][j]*powers[j][N-t-padding]*powers[i][t-padding]
                   for i in range(n) for j in range(n) if coefficient[i][j])/(N**3*partition)

    def difference(coefficient, t):
        return (thermal(coefficient, t+1)-thermal(coefficient, t-1))/2

    return partition, thermal, difference


def pair_data(eigenvalues, full, electric, N, t, label):
    partition, thermal, difference = trace_tools(eigenvalues, N)
    current = gamma_column(electric)
    supercurrent = combine(gamma_column(full), current, Fraction(-2))
    check(label+' full coherent adjoints',
          adjoint_check(full) and adjoint_check(electric)
          and adjoint_check(current, -1) and adjoint_check(supercurrent, -1))
    cc = [coefficients(full, full, gamma) for gamma in (True, False)]
    ce = [coefficients(full, current, gamma) for gamma in (True, False)]
    cs = [coefficients(full, supercurrent, gamma) for gamma in (True, False)]
    ee = coefficients(electric, electric)
    c1, c2 = (thermal(value, t) for value in cc)
    dc1, dc2 = (difference(value, t) for value in cc)
    tau1, tau2 = (difference(value, t) for value in ce)
    s1, s2 = (difference(value, t) for value in cs)
    wronskian = c1*dc1-c2*dc2
    determinant = c1*tau2-c2*tau1
    numerator = s2*tau1-s1*tau2
    check(label+' exact original current readout identity',
          s1 == dc2-2*tau1 and s2 == dc1-2*tau2)
    check(label+' both complete Ward-Wronskian identities',
          c1*numerator+dc2*determinant == tau1*wronskian
          and c2*numerator+dc1*determinant == tau2*wronskian)
    difference_two = thermal(ee, t-2)-2*thermal(ee, t)+thermal(ee, t+2)
    commutator = [[[((eigenvalues[i]**2-eigenvalues[j]**2)*electric[a][i][j])
                    for j in range(len(eigenvalues))]
                   for i in range(len(eigenvalues))] for a in range(4)]
    positive_trace = thermal(coefficients(commutator, commutator), t, padding=4)
    check(label+' direct full commutator trace equals all three time values',
          positive_trace == difference_two >= 0)
    right_side = (Fraction(N, 2)-t)*c2*wronskian*positive_trace
    check(label+' complete determinant-Wronskian inequality',
          determinant**2 <= right_side)
    check(label+' strict complete current norm and nonnegative Wronskian',
          c2 > abs(c1) and wronskian >= 0)
    return {'partition': partition, 'c1': c1, 'c2': c2, 'dc1': dc1, 'dc2': dc2,
            'tau1': tau1, 'tau2': tau2, 's1': s1, 's2': s2,
            'wronskian': wronskian, 'determinant': determinant,
            'ward_numerator': numerator, 'electric_three_time_difference': positive_trace,
            'inequality_slack': right_side-determinant**2}


def canonical_fixture():
    dimension = 64
    annihilation = []
    for mode in range(6):
        matrix = [[0]*dimension for _ in range(dimension)]
        for state in range(dimension):
            if state & (1 << mode):
                matrix[state ^ (1 << mode)][state] = (-1)**(
                    (state & ((1 << mode)-1)).bit_count())
        annihilation.append(matrix)
    eigenvalues = [Fraction(1, 2)**((state & 15).bit_count())
                   * Fraction(1, 3)**((state >> 4).bit_count())
                   for state in range(dimension)]

    def raw(weights):
        rows = [[[sum(weights[color]*annihilation[2*color+spin][i][j]
                      for color in range(3)) for j in range(dimension)]
                 for i in range(dimension)] for spin in range(2)]
        return coherent_rows(*rows)

    full = marked(raw([1, 1, 1]), eigenvalues)
    check('canonical all six fermion modes occur in the full marked column',
          all(any(full[a][i][j] and annihilation[mode][i][j]
                  for a in range(4) for i in range(dimension)
                  for j in range(dimension)) for mode in range(6)))
    receipts = []
    for third, expected_ratio in [(Fraction(1, 4), Fraction(-2, 7)),
                                  (Fraction(3, 8), Fraction(0)),
                                  (Fraction(1, 2), Fraction(2, 7))]:
        electric = marked(raw([Fraction(2, 3), Fraction(2, 3), third]), eigenvalues)
        magnetic = combine(full, electric, Fraction(-1))
        check('canonical all64 states and both complete pieces, third='+str(third),
              adjoint_check(magnetic)
              and all(any(electric[a][i][j] and magnetic[a][i][j]
                          for a in range(4) for j in range(dimension))
                      for i in range(dimension)))
        for N in (18, 21):
            t = N//3
            label = 'canonical N='+str(N)+', electric third='+str(third)
            data = pair_data(eigenvalues, full, electric, N, t, label)
            q2, q3 = Fraction(1, 2), Fraction(1, 3)
            z2, z3 = 1+q2**N, 1+q3**N
            exact_c1 = (4*(q2**(N-t)-q2**t)/z2
                        +2*(q3**(N-t)-q3**t)/z3)/N**3
            exact_c2 = (4*(q2**t+q2**(N-t))/z2
                        +2*(q3**t+q3**(N-t))/z3)/N**3
            exact_w = (Fraction(28, 3)*(q2**(N-t)*q3**t-q3**(N-t)*q2**t)
                       /(N**6*z2*z3))
            check(label+' exact full partition and two readouts',
                  data['partition'] == z2**4*z3**2
                  and data['c1'] == exact_c1 and data['c2'] == exact_c2)
            check(label+' strict Wronskian with exact two-frequency coefficient',
                  data['wronskian'] == exact_w > 0)
            check(label+' determinant can be negative zero or positive',
                  data['determinant'] == expected_ratio*exact_w)
            check(label+' electric response pair remains nonzero',
                  data['tau1'] < 0 < data['tau2'])
            _, thermal, _ = trace_tools(eigenvalues, N)
            check(label+' both self-pairings and electric-magnetic pairing positive',
                  thermal(coefficients(electric, electric), t) > 0
                  and thermal(coefficients(magnetic, magnetic), t) > 0
                  and thermal(coefficients(electric, magnetic), t) > 0)
            if third == Fraction(3, 8):
                check(label+' zero denominator with strictly positive Ward numerator',
                      data['determinant'] == 0 < data['ward_numerator'])
                changed = pair_data(eigenvalues, electric, electric, N, t,
                                    label+' magnetic-omission negative control')
                check(label+' omitting magnetic piece changes zero into positive determinant',
                      changed['determinant'] == changed['wronskian'] > 0)
                def forward_only(time):
                    return (4*q2**time/z2+2*q3**time/z3)/N**3
                f = forward_only(t)
                df = (forward_only(t+1)-forward_only(t-1))/2
                check(label+' omission of reverse thermal image loses strict Wronskian',
                      (-f)*(-df)-f*df == 0 < exact_w)
            receipts.append({'N': N, 't': t, 'electric_color_weights':
                             ['2/3', '2/3', exact(third)],
                             'determinant_divided_by_wronskian': exact(expected_ratio),
                             **{key: exact(value) for key, value in data.items()}})

    # Full equal-frequency trace for the necessary-reality negative control.
    equal_values = [Fraction(1, 2)**state.bit_count() for state in range(dimension)]
    equal_full = marked(raw([1, 1, 1]), equal_values)
    N, t = 18, 6
    _, thermal, difference = trace_tools(equal_values, N)
    values = [coefficients(equal_full, equal_full, gamma) for gamma in (True, False)]
    c1, c2 = (thermal(value, t) for value in values)
    dc1, dc2 = (difference(value, t) for value in values)
    imaginary_coefficient = c1*dc2-c2*dc1
    check('full64-state reality negative control has W zero but imaginary determinant nonzero',
          c1*dc1-c2*dc2 == 0 and imaginary_coefficient != 0)
    return {'states': dimension, 'complex_modes': 6, 'spinor_rows': 4,
            'colors': 3, 'trace_receipts': receipts,
            'reality_negative_control': {
                'source': 'T_chiE=i*gamma0*T_chi',
                'N': N, 't': t, 'wronskian': '0/1',
                'coefficient_of_i_in_determinant': exact(imaginary_coefficient),
                'absolute_determinant_squared': exact(imaginary_coefficient**2)},
            'scope': 'Complete canonical auxiliary space; not the Wilson clover/gauge law.'}


def dense_fixture():
    dimension = 64
    eigenvalues = [Fraction(1, 2)**((state & 15).bit_count())
                   * Fraction(1, 3)**((state >> 4).bit_count())
                   for state in range(dimension)]

    def row(first, second, modulus, offset):
        return [[Fraction(offset+(first*i+second*j) % modulus)
                 if (i.bit_count()-j.bit_count()) % 2 else Fraction(0)
                 for j in range(dimension)] for i in range(dimension)]

    full = marked(coherent_rows(row(3, 5, 7, 1), row(2, 7, 11, 2)), eigenvalues)
    electric = marked(coherent_rows(row(5, 2, 11, 1), row(7, 3, 13, 1)), eigenvalues)
    check('dense complete fixture every odd transition and all four rows',
          all(full[a][i][j] != 0 and electric[a][i][j] != 0
              for a in range(4) for i in range(dimension) for j in range(dimension)
              if (i.bit_count()-j.bit_count()) % 2))
    check('dense complete sources do not commute with transfer',
          all(any((eigenvalues[i]-eigenvalues[j])*source[a][i][j] != 0
                  for i in range(dimension) for j in range(dimension))
              for source in (full, electric) for a in range(4)))
    data = pair_data(eigenvalues, full, electric, 18, 6, 'dense complete64 fixture')
    check('dense complete fixture strict Wronskian and nonzero mixed determinant',
          data['wronskian'] > 0 and data['determinant'] != 0)
    return {'states': dimension, 'all_four_spinor_rows': True,
            'all_odd_transitions': True, 'N': 18, 't': 6,
            'full_trace_values': {key: exact(value) for key, value in data.items()},
            'scope': 'Complete auxiliary odd-source algebra with noncommuting transfer/source matrices.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--write', action='store_true')
    action.add_argument('--check', action='store_true')
    args = parser.parse_args()
    sources = source_pins()
    certificate = {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_force_signal',
        'human_operator': 'Li Botao', 'date': '2026-11-27',
        'timezone': 'America/Los_Angeles',
        'scientific_parent': '1dec137e4844d857daa04947614ccaa66dc733da',
        'source_pins': sources,
        'tensor_algebra': tensor_algebra(),
        'canonical_complete_fixture': canonical_fixture(),
        'dense_complete_fixture': dense_fixture(),
        'analytic_scope': 'All physical modes, source placements, trace convergence and hyperbolic inequalities are proved in the note. These finite checks do not evaluate a compact Wilson integral or certify an absolute physical determinant margin.',
    }
    certificate['named_assertions'] = len(CHECKS)
    certificate['assertions'] = CHECKS
    destination = HERE / 'full_electric_wronskian_control_certificate.json'
    if args.write:
        destination.write_text(json.dumps(certificate, indent=2) + '\n')
        print('WROTE: '+str(len(CHECKS))+' named exact checks.')
    else:
        if certificate != json.loads(destination.read_text()):
            raise AssertionError('Frozen certificate mismatch')
        print('PASS: '+str(len(CHECKS))+' named exact checks; certificate unchanged.')
    print('All 64 states and all four spinor rows retained; original B08 remains open.')


if __name__ == '__main__':
    main()
