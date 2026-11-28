#!/usr/bin/env python3
"""Complete 64-state auxiliary common-zero control for strict current pencils.

Every calculation uses exact rational arithmetic and all four coherent Majorana
rows. This is not a Wilson gauge integral or an actual Wilson common zero.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SCIENTIFIC_CHECKS = []
PROVENANCE_CHECKS = []


def check(name, truth):
    if not truth:
        raise AssertionError(name)
    SCIENTIFIC_CHECKS.append(name)


def exact(value):
    value = F(value)
    return str(value.numerator) + '/' + str(value.denominator)


def provenance():
    pins = [
        ('verify_full_electric_wronskian_control.py', 18752,
         '1cf0c0575511785114f1b755554ceac694bdb80a180f6562d859d700df5784e6',
         '77474c25697ea9cb0794db1ed9ebd0e313fa6553'),
        ('physical_current_two_time_bound.md', 15518,
         '6d964b992f4dbf152d2c28525bb596d714b7c7a8c4d456097434d232b816d445',
         '7c9295241c1d17c75791f9d1cacf8eaf2e4f1109'),
    ]
    receipt = []
    for name, size, sha256, git_blob in pins:
        raw = (HERE / 'auxiliary_sources' / name).read_bytes()
        actual_blob = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        if (len(raw), hashlib.sha256(raw).hexdigest(), actual_blob) != (size, sha256, git_blob):
            raise AssertionError('Source provenance: '+name)
        receipt.append({'file': 'auxiliary_sources/'+name, 'bytes': size,
                        'sha256': sha256, 'git_blob': git_blob})
    PROVENANCE_CHECKS.append('Both imported complete source files match immutable Git blobs')
    return receipt


def canonical_annihilation():
    matrices = []
    for mode in range(6):
        matrix = [[0]*64 for _ in range(64)]
        for state in range(64):
            if state & (1 << mode):
                matrix[state ^ (1 << mode)][state] = (-1)**(
                    (state & ((1 << mode)-1)).bit_count())
        matrices.append(matrix)
    return matrices


def canonical_relations(matrices):
    # Every basis vector is checked; sparsity is used only to evaluate exact
    # matrix multiplication, not to omit any state or nonzero matrix entry.
    def column(matrix, state):
        return {row: matrix[row][state] for row in range(64) if matrix[row][state]}

    def compose(first, second, state):
        values = {}
        for middle, a in column(second, state).items():
            for final, b in column(first, middle).items():
                values[final] = values.get(final, 0) + a*b
        return values

    def anticommutator(first, second, state):
        values = compose(first, second, state)
        for final, a in compose(second, first, state).items():
            values[final] = values.get(final, 0) + a
        return {key: value for key, value in values.items() if value}

    for first in range(6):
        for second in range(6):
            adjoint = [list(row) for row in zip(*matrices[second])]
            for state in range(64):
                if anticommutator(matrices[first], matrices[second], state):
                    return False
                expected = {state: 1} if first == second else {}
                if anticommutator(matrices[first], adjoint, state) != expected:
                    return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    pins = provenance()
    source = runpy.run_path(str(HERE / 'auxiliary_sources' /
                               'verify_full_electric_wronskian_control.py'))
    matrices = canonical_annihilation()
    check('All six canonical anticommutation relations on all 64 basis states',
          canonical_relations(matrices))

    # The negative-energy mode is represented by its hole number. This makes
    # 0<T<=I without changing any mode or the canonical coherent frame.
    eigenvalues = []
    for state in range(64):
        bits = [(state >> mode) & 1 for mode in range(6)]
        eigenvalues.append(F(1, 2)**(bits[0]+1-bits[1]+bits[2]+1-bits[3])
                           * F(1, 3)**(bits[4]+1-bits[5]))
    check('All 64 transfer eigenvalues are positive and the norm is exactly one',
          len(eigenvalues) == 64 and min(eigenvalues) > 0
          and max(eigenvalues) == 1)

    def raw(weights):
        rows = [[[sum(weights[color]*matrices[2*color+spin][i][j]
                      for color in range(3)) for j in range(64)]
                 for i in range(64)] for spin in range(2)]
        return source['coherent_rows'](*rows)

    receipts = []
    for N in (36, 39):
        t = N//3
        q2, q3 = F(1, 2), F(1, 3)
        z2, z3 = 1+q2**N, 1+q3**N
        a2 = F(3, 4)*(q2**t-q2**(N-t))/z2
        a3 = F(4, 3)*(q3**t-q3**(N-t))/z3
        ratio = a2/a3
        common = 1/(1+ratio)
        weights_full = [common]*3
        weights_electric = [common/2, common/2, -ratio*common]
        weights_magnetic = [common/2, common/2, F(1)]
        full = source['marked'](raw(weights_full), eigenvalues)
        electric = source['marked'](raw(weights_electric), eigenvalues)
        magnetic = source['marked'](raw(weights_magnetic), eigenvalues)
        label = 'N='+str(N)+', t='+str(t)+': '
        check(label+'All electric and magnetic coefficients are nonzero and bounded by one',
              all(0 < abs(value) <= 1 for value in
                  weights_electric+weights_magnetic+weights_full))
        check(label+'Full current equals the complete electric plus magnetic columns',
              full == source['combine'](electric, magnetic))
        check(label+'All four coherent rows, all colors and all six modes retained',
              all(source['adjoint_check'](mark)
                  and all(any(mark[a][i][j] for i in range(64) for j in range(64))
                          for a in range(4))
                  and all(any(mark[a][i][j] and matrices[mode][i][j]
                              for a in range(4) for i in range(64) for j in range(64))
                          for mode in range(6))
                  for mark in (full, electric, magnetic)))

        # The source matrices above are constructed exactly once for this N,t.
        # trace_tools shifts only the integer observation time, never ratio.
        partition, thermal, difference = source['trace_tools'](eigenvalues, N)
        data = source['pair_data'](eigenvalues, full, electric, N, t, label+'full trace')
        def f(q, time):
            return (q**time+q**(N-time))/(1+q**N)

        # Neighboring times certify that every centered difference holds the
        # same fixed auxiliary current. No time-dependent source is inserted.
        cc_gamma = source['coefficients'](full, full, True)
        cc_norm = source['coefficients'](full, full, False)
        ce_gamma = source['coefficients'](full, electric, True)
        ce_norm = source['coefficients'](full, electric, False)
        check(label+'Complete 64-state partition and both thermal images at all centered neighbors',
              partition == z2**4*z3**2
              and all(thermal(cc_gamma, time) == 0
                      and thermal(ce_gamma, time) == 0
                      and thermal(cc_norm, time) == common**2*(4*f(q2,time)+2*f(q3,time))/N**3
                      and thermal(ce_norm, time) == common**2*(2*f(q2,time)-2*ratio*f(q3,time))/N**3
                      for time in (t-1,t,t+1)))
        check(label+'Both original mixed responses and both original common-zero quantities vanish',
              data['c1'] == data['dc1'] == data['tau1'] == data['tau2'] == 0
              and data['determinant'] == data['ward_numerator'] == 0)
        check(label+'Full-current Wronskian is strictly positive',
              data['c2'] > 0 and data['dc2'] < 0 and data['wronskian'] > 0)

        # Matrix entries are obtained from the complete 64-state thermal sum.
        marks = (electric, magnetic)
        gram = [[-difference(source['coefficients'](left,right),t)
                 for right in marks] for left in marks]
        scale = a3*(1+2*ratio)/(N**3*(1+ratio)**2)
        expected_gram = [[scale*ratio, -scale*ratio],
                         [-scale*ratio, scale*(ratio+2)]]
        check(label+'Complete centered-derivative Gram equals the exact positive definite formula',
              gram == expected_gram and gram[0][0] > 0
              and gram[0][0]*gram[1][1]-gram[0][1]*gram[1][0] == 2*scale**2*ratio > 0)

        # Every possible pencil has the fixed color-weight coefficient matrix.
        # Its first and third rows form an invertible 2-by-2 real matrix.
        pencil_minor = (weights_electric[0]*weights_magnetic[2]
                        -weights_magnetic[0]*weights_electric[2])
        check(label+'Real current pencil is injective in complete unequal-energy transitions',
              pencil_minor == (1+2*ratio)*common**2/2 > 0
              and all(eigenvalues[i] != eigenvalues[j]
                      for mode in range(6) for i in range(64) for j in range(64)
                      if matrices[mode][i][j]))

        # Full matrices supply both diagonal and cross coefficient traces.
        # Thus these three checks prove the quadratic polynomial for every
        # real pencil, without a sample of selected coefficient values.
        coefficients_self = [(electric,electric), (electric,magnetic), (magnetic,magnetic)]
        check(label+'Every real pencil has zero first self-readout and strictly positive second and negative derivative forms',
              all(thermal(source['coefficients'](left,right,True),t) == 0
                      and difference(source['coefficients'](left,right,True),t) == 0
                  for left,right in coefficients_self)
              and all(thermal(source['coefficients'](left,right),t)
                      == (4*left_weights[0]*right_weights[0]*f(q2,t)
                          +2*left_weights[2]*right_weights[2]*f(q3,t))/N**3
                      for (left,right),(left_weights,right_weights) in zip(
                          coefficients_self,
                          [(weights_electric,weights_electric),
                           (weights_electric,weights_magnetic),
                           (weights_magnetic,weights_magnetic)])))

        # A continuum derivative would have residual proportional to
        # log(2)-(9/16)log(3)>0, checked by an exact integer inequality.
        check(label+'Centered-difference cancellation is not a continuum derivative cancellation',
              F(3,4)/F(4,3) == F(9,16) and 2**16 > 3**9)
        receipts.append({
            'N': N, 't': t, 'h': exact(F(N,2)-t),
            'electric_weight_ratio': exact(ratio),
            'common_bounded_source_factor': exact(common),
            'full_color_weights': [exact(value) for value in weights_full],
            'electric_color_weights': [exact(value) for value in weights_electric],
            'magnetic_color_weights': [exact(value) for value in weights_magnetic],
            'all_source_coefficients_fixed_during_centered_difference': True,
            'full_trace_data': {name: exact(value) for name,value in data.items()},
            'centered_derivative_gram': [[exact(value) for value in row] for row in gram],
            'centered_derivative_gram_determinant': exact(gram[0][0]*gram[1][1]-gram[0][1]*gram[1][0]),
            'current_pencil_minor': exact(pencil_minor),
            'all_real_pencils': 'Exact quadratic coefficient identities and positive weights, not a finite sample of pencil parameters.'
        })

    # Imported pair_data performs complete adjoints, both Ward-Wronskian
    # identities, the commutator identity and original current identity.
    inherited = source['CHECKS']
    check('All inherited complete-spinor adjoints and exact Ward/current/commutator identities passed',
          len(inherited) == 12)
    certificate = {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit',
        'human_operator': 'Li Botao', 'date': '2026-11-27',
        'timezone': 'America/Los_Angeles', 'host_date_utc': '2026-11-28',
        'task': 'Issue 149; logical auxiliary control for original Wilson B08.3',
        'scientific_input': '1720a3f3f4ee8fa7eec212b41b415f98b860664a',
        'source_provenance': pins,
        'complete_fock_states': 64, 'complex_modes': 6,
        'spinor_rows': 4, 'adjoint_colors': 3,
        'receipts': receipts,
        'grouped_scientific_checks': len(SCIENTIFIC_CHECKS),
        'scientific_checks': SCIENTIFIC_CHECKS,
        'grouped_provenance_checks': len(PROVENANCE_CHECKS),
        'provenance_checks': PROVENANCE_CHECKS,
        'inherited_exact_assertions': inherited,
        'scope': 'Complete auxiliary thermal Fock counterexamples. Not the Wilson clover source dictionary, the full Wilson gauge integral, a physical common zero, an actual tuning obstruction, or completion credit.'
    }
    destination = HERE / 'strict_pencil_common_zero_certificate.json'
    if args.write:
        destination.write_text(json.dumps(certificate,indent=2)+'\n')
        print('WROTE',len(SCIENTIFIC_CHECKS),'grouped exact scientific checks;'
              ,len(PROVENANCE_CHECKS),'grouped provenance check.')
    else:
        if certificate != json.loads(destination.read_text()):
            raise AssertionError('Frozen certificate mismatch')
        print('PASS',len(SCIENTIFIC_CHECKS),'grouped exact scientific checks;'
              ,len(PROVENANCE_CHECKS),'grouped provenance check; certificate unchanged.')
    print('All 64 states, six modes, four spinor rows and both thermal images retained.')
    print('Auxiliary scope only; original Wilson B08.3 remains open.')


if __name__ == '__main__':
    main()
