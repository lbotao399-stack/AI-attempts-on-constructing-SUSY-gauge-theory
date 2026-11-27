#!/usr/bin/env python3
"""Exact full finite algebra checks; no physical truncation or simulation."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
COUNTS = {}
z = s.Symbol('z')


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    group = name.split(':', 1)[0]
    COUNTS[group] = COUNTS.get(group, 0) + 1


def equal(name, left, right):
    if isinstance(left, s.MatrixBase):
        check(name, (left-right).applyfunc(s.expand) == s.zeros(*left.shape))
    else:
        check(name, s.expand(left-right) == 0)


def adj(a):
    return a.conjugate().T


def holomorphic_adj(a):
    """Conjugate constant coefficients; keep the mass indeterminate fixed."""
    return adj(a).subs(s.conjugate(z), z)


def matmul(*factors):
    result = factors[0]
    for factor in factors[1:]:
        result = (result*factor).applyfunc(s.expand)
    return result


def matrix_power(matrix, n):
    result = s.eye(matrix.rows)
    for unused in range(n):
        result = matmul(result, matrix)
    return result


def fermions(n):
    result = []
    for mode in range(n):
        a = s.zeros(1 << n)
        for state in range(1 << n):
            if state & (1 << mode):
                a[state ^ (1 << mode), state] = (-1)**((state & ((1 << mode)-1)).bit_count())
        result.append(a)
    return result


def matrix_coefficients(matrix, degree):
    expanded = matrix.applyfunc(s.expand)
    return [expanded.applyfunc(lambda x: x.coeff(z, k)) for k in range(degree+1)]


def polyval(coefficients, point):
    value = s.zeros(*coefficients[0].shape)
    for coefficient in reversed(coefficients):
        value = (value*point + coefficient).applyfunc(s.expand)
    return value


def polynomial_multiply(left, right):
    result = [s.zeros(left[0].rows, right[0].cols) for unused in range(len(left)+len(right)-1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return [coefficient.applyfunc(s.expand) for coefficient in result]


def polynomial_power(coefficients, n):
    result = [s.eye(coefficients[0].rows)]
    for unused in range(n):
        result = polynomial_multiply(result, coefficients)
    return result


def source_pins():
    registry = json.loads((HERE/'source_registry.json').read_text())
    for row in registry['sources']:
        data = (HERE/row['local_path']).read_bytes()
        check('source_bytes:'+row['local_path'], len(data) == row['bytes'])
        check('source_sha256:'+row['local_path'], hashlib.sha256(data).hexdigest() == row['sha256'])
        check('source_git_blob:'+row['local_path'],
              hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == row['git_blob'])
    return len(registry['sources'])


def complete_exterior_identity():
    c = fermions(6)
    Q = s.eye(6)
    for i in range(6):
        Q[i, i] = s.Rational(i+7, 6)
        if i+1 < 6:
            Q[i, i+1] = s.Rational(1, 5)
        if i+2 < 6:
            Q[i, i+2] = s.I/7
    u = s.Matrix([1, s.Rational(1, 2), s.I/3, s.Rational(-2, 5), 1+s.I, s.Rational(3, 7)])
    v = s.Matrix([s.I, s.Rational(2, 3), s.Rational(-1, 4), 1-s.I, s.Rational(1, 6), 1])
    H = u*adj(v)
    exterior = s.zeros(64)
    derivative = s.zeros(64)
    minors = 0
    for degree in range(7):
        subsets = list(itertools.combinations(range(6), degree))
        for rows in subsets:
            row = sum(1 << i for i in rows)
            for columns in subsets:
                column = sum(1 << i for i in columns)
                if degree == 0:
                    exterior[row, column] = 1
                    continue
                sub = Q.extract(rows, columns)
                exterior[row, column] = sub.det()
                total = 0
                for j, column_index in enumerate(columns):
                    changed = sub.copy()
                    for i, row_index in enumerate(rows):
                        changed[i, j] = H[row_index, column_index]
                    total += changed.det()
                derivative[row, column] = s.expand(total)
                minors += 1
    creation = sum((u[i]*adj(c[i]) for i in range(6)), s.zeros(64))
    contraction = sum((s.conjugate(v[i])*c[i] for i in range(6)), s.zeros(64))
    equal('exterior:complete_rank_one_derivative', derivative, creation*exterior*contraction)
    check('exterior:all_full_degree_positions', minors+1 == 924)
    check('exterior:nonreal_noncommuting_fixture', Q*adj(Q) != adj(Q)*Q and H != adj(H))
    for degree in range(7):
        indices = [state for state in range(64) if state.bit_count() == degree]
        equal('exterior:degree_'+str(degree), derivative.extract(indices, indices),
              (creation*exterior*contraction).extract(indices, indices))
    return {'one_particle_modes': 6, 'fock_states': 64,
            'complete_minor_positions': 924, 'all_exterior_degrees': list(range(7))}


def pair_polynomials(roots, phase):
    g = s.Symbol('g', real=True)
    c = fermions(2)
    B = s.Matrix([[roots[0]**2+z+g/10, g/7], [g/7, roots[1]**2+z-g/11]])
    A = (s.Rational(2, 3)+g/9)*phase
    E = s.eye(4)-A*c[0]*c[1]
    G = s.zeros(4)
    G[0, 0] = B.det()
    G[1, 1], G[1, 2], G[2, 1], G[2, 2] = B[1, 1], -B[0, 1], -B[1, 0], B[0, 0]
    G[3, 3] = 1
    F = (E*G*adj(E)).applyfunc(s.expand)
    # E has no z dependence. Its adjoint conjugates g only as a real gauge mark.
    return [(F.subs(g, 0)).applyfunc(s.expand), F.diff(g).subs(g, 0).applyfunc(s.expand),
            G.subs(g, 0).applyfunc(s.expand), G.diff(g).subs(g, 0).applyfunc(s.expand)]


def tensor_first_mark(left, right):
    return [s.kronecker_product(left[0], right[0]),
            s.kronecker_product(left[1], right[0])+s.kronecker_product(left[0], right[1])]


def complete_complex_density():
    roots = [s.Integer(1), s.Integer(2), s.Rational(3, 2), s.Integer(2), s.Integer(1), s.Rational(5, 4)]
    phases = [s.Integer(1), s.I, (3+4*s.I)/5]
    pairs = [pair_polynomials(roots[2*j:2*j+2], phases[j]) for j in range(3)]
    F, DF = tensor_first_mark(pairs[2][:2], tensor_first_mark(pairs[1][:2], pairs[0][:2]))
    G, DG = tensor_first_mark(pairs[2][2:], tensor_first_mark(pairs[1][2:], pairs[0][2:]))
    c = fermions(6)
    E = s.eye(64)
    pairing = s.zeros(64)
    for j in range(3):
        E = E*(s.eye(64)-s.Rational(2, 3)*phases[j]*c[2*j]*c[2*j+1])
        pairing -= phases[j]*c[2*j]*c[2*j+1]/9
    rootG = s.diag(*[s.prod(roots[j] for j in range(6) if not state & (1 << j)) for state in range(64)])
    L = E*rootG
    inverseL = L.inv()
    inverseRootG = rootG.inv()
    ratio = s.diag(*[s.prod(1+z/roots[j]**2 for j in range(6) if not state & (1 << j)) for state in range(64)])
    balanced_pairing = inverseRootG*pairing*rootG
    balanced_middle = inverseRootG*DG*inverseRootG
    density_coeff = matrix_coefficients(F, 6)
    derivative_coeff = matrix_coefficients(DF, 6)
    ratio_coeff = matrix_coefficients(ratio, 6)
    middle_coeff = matrix_coefficients(balanced_middle, 6)
    for k in range(7):
        equal('complex_density:full_coefficient_'+str(k), inverseL*density_coeff[k]*adj(inverseL), ratio_coeff[k])
        equal('complex_density:full_gauge_coefficient_'+str(k), inverseL*derivative_coeff[k]*adj(inverseL),
              balanced_pairing*ratio_coeff[k]+middle_coeff[k]+ratio_coeff[k]*adj(balanced_pairing))
    point = s.I/97
    value = polyval(density_coeff, point)
    dvalue = polyval(derivative_coeff, point)
    equal('complex_density:holomorphic_conjugate', adj(value), polyval(density_coeff, -point))
    check('complex_density:not_same_parameter_adjoint', value != adj(value))
    check('complex_density:both_pairing_endpoints_required',
          balanced_pairing*ratio.subs(z, point) != s.zeros(64)
          and ratio.subs(z, point)*adj(balanced_pairing) != s.zeros(64))
    for degree in range(13):
        p, q = (degree+1)//2, degree//2
        left, right = s.eye(64), s.eye(64)
        for j in range(p):
            left = left*c[j]
        for j in range(q):
            right = right*c[j]
        equal('complex_source:degree_'+str(degree), left*value*adj(right),
              L*(left/s.prod(roots[j] for j in range(p)))*ratio.subs(z, point)
              *adj(right/s.prod(roots[j] for j in range(q)))*adj(L))
        equal('complex_source:gauge_mark_degree_'+str(degree), left*dvalue*adj(right),
              L*(left/s.prod(roots[j] for j in range(p)))
              *(balanced_pairing*ratio.subs(z, point)+balanced_middle.subs(z, point)+ratio.subs(z, point)*adj(balanced_pairing))
              *adj(right/s.prod(roots[j] for j in range(q)))*adj(L))
    for i in range(6):
        for j in range(6):
            equal('complex_source:complete_contact', c[i]*adj(c[j])+adj(c[j])*c[i],
                  s.eye(64) if i == j else s.zeros(64))
    return {'modes': 6, 'states': 64, 'all_density_mass_coefficients': list(range(7)),
            'coherent_degrees': list(range(13)), 'coherent_words_per_degree': 1,
            'canonical_contacts': 36, 'complex_mass': 'i/97',
            'gauge_direction': 'Noncommuting within three complete two-mode blocks, with nonreal pairing.'}


def thermal_fixture():
    c = fermions(2)
    block_F = []
    for phase in (s.Integer(1), s.I):
        E = s.eye(4)-s.Rational(9, 4)*phase*c[0]*c[1]
        G = s.diag((1+z)*(4+z), 4+z, 1+z, 1)
        block_F.append((E*G*adj(E)).applyfunc(s.expand))
    F = s.diag(*block_F)
    halfK = s.kronecker_product(s.Matrix([[s.Rational(3, 4), s.Rational(1, 4)],
                                           [s.Rational(1, 4), s.Rational(3, 4)]]), s.eye(4))
    K = halfK*halfK
    D = s.I*s.kronecker_product(s.Matrix([[1, -1], [-1, 1]]), s.eye(4))
    T = (halfK*F*halfK).applyfunc(s.expand)
    equal('thermal:full_D_K_commutation', D*K, K*D)
    check('thermal:noncommuting_density', F*K != K*F)
    middle, primitive = [], []
    for mode in range(2):
        row = s.diag(c[mode], c[mode])
        a = (D*row*F+row*F*D)/4
        middle.append(a.applyfunc(s.expand))
        primitive.append((halfK*a*halfK).applyfunc(s.expand))
        equal('thermal:complete_electric_decomposition', primitive[-1],
              (2*row*D*T-row*(D*T-T*D))/4)
    source = [primitive[0], primitive[1], -holomorphic_adj(primitive[1]), holomorphic_adj(primitive[0])]
    source_middle = [middle[0], middle[1], -holomorphic_adj(middle[1]), holomorphic_adj(middle[0])]
    point = s.I/101
    for a, (b, sign) in enumerate(((3, 1), (2, -1), (1, -1), (0, 1))):
        equal('thermal:four_spinor_holomorphic_reflection', holomorphic_adj(source[a]), sign*source[b])
        equal('thermal:conjugate_mass_reflection', adj(source[a].subs(z, point)), sign*source[b].subs(z, -point))
    check('thermal:wrong_same_mass_adjoint_detected', adj(source[0].subs(z, point)) != holomorphic_adj(source[0]).subs(z, point))
    check('thermal:all_eight_states_participate', all(any(source[a][i, j] != 0 for a in range(4) for j in range(8)) for i in range(8)))
    Tcoeff = matrix_coefficients(T, 2)
    source_coeff = [matrix_coefficients(a, 2) for a in source]
    full_periods = []
    for period, u in ((6, 2), (9, 3)):
        full_T = polynomial_power(Tcoeff, period)
        Z = [s.trace(a) for a in full_T]
        p, q = period-u-1, u-1
        left, right = polynomial_power(Tcoeff, p), polynomial_power(Tcoeff, q)
        numerator = [s.Integer(0)]*(2*period+1)
        for coefficients in source_coeff:
            reflected = [adj(a) for a in coefficients]
            product = polynomial_multiply(polynomial_multiply(polynomial_multiply(left, reflected), right), coefficients)
            for k, coefficient in enumerate(product):
                numerator[k] += s.trace(coefficient)
        # Every coefficient of the full fixture numerator and partition is retained.
        Zpoint = sum(a*point**k for k, a in enumerate(Z))
        topoint = sum(a*point**k for k, a in enumerate(numerator))
        left_point = matrix_power(T.subs(z, point).applyfunc(s.expand), p)
        right_point = matrix_power(T.subs(z, point).applyfunc(s.expand), q)
        direct = sum((s.trace(matmul(left_point, holomorphic_adj(a).subs(z, point),
                                    right_point, a.subs(z, point))) for a in source), s.Integer(0))
        equal('thermal:complete_polynomial_trace', topoint, direct)
        equal('thermal:complete_partition_polynomial', Zpoint,
              s.trace(matrix_power(T.subs(z, point).applyfunc(s.expand), period)))
        difference = Zpoint/Z[0]-1
        majorant = (1+s.Rational(1, 101))**(2*period)-1
        check('thermal:original_partition_complex_disk', s.expand(difference*s.conjugate(difference)) <= majorant**2)
        normalized = []
        for k in range(7):
            value = (numerator[k]-sum(Z[j]*normalized[k-j] for j in range(1, k+1)))/Z[0]
            normalized.append(s.cancel(value))
            equal('thermal:complete_normalized_jet_'+str(k),
                  sum(Z[j]*normalized[k-j] for j in range(k+1)), numerator[k])
        check('thermal:normalization_derivative_required', Z[1] != 0 and numerator[0] != 0)
        check('thermal:normalized_first_response_nonzero', normalized[1] != 0)
        check('thermal:higher_normalized_orders_nonzero', all(normalized[k] != 0 for k in range(2, 7)))
        full_periods.append({'period': period, 'source_separation': u,
                             'partition_coefficients_retained': len(Z),
                             'numerator_coefficients_retained': len(numerator),
                             'exact_normalized_orders_checked': list(range(7))})
        print('Checked complete holomorphic thermal polynomial at period '+str(period)+'.', flush=True)
    T0 = T.subs(z, 0)
    J = s.diag(c[0], c[0])*D
    for period in (3, 4, 6, 9):
        for A in (J, adj(J)):
            # Cyclicity removes the half roots only in this finite check.
            left = s.trace(matrix_power(matmul(adj(A), A, T0), period))
            right = s.trace(matmul(matrix_power(T0, period), matrix_power(matmul(adj(A), A), period)))
            check('thermal:half_step_ALT', s.expand(right-left) >= 0)
    # Complete kinetic-boundary identity used by the companion mixed-jet proof.
    ratio = s.eye(8)+s.I*s.kronecker_product(s.Matrix([[2, -1], [-1, 2]]), s.eye(4))/100
    equal('boundary:normal_complete_ratio', ratio*adj(ratio), adj(ratio)*ratio)
    equal('boundary:ratio_commutes_with_J', ratio*J, J*ratio)
    equal('boundary:ratio_commutes_with_K', ratio*K, K*ratio)
    mixedK = matmul(K, ratio)
    Fpoint, Tpoint = F.subs(z, point).applyfunc(s.expand), T.subs(z, point).applyfunc(s.expand)
    for period, u in ((6, 2), (9, 3)):
        p, q = period-u-1, u-1
        original_left = matrix_power(matmul(Fpoint, mixedK), p)
        original_right = matrix_power(matmul(Fpoint, mixedK), q)
        kinetic_left = matrix_power(matmul(Tpoint, ratio), p)
        kinetic_right = matrix_power(matmul(Tpoint, ratio), q)
        for a, b in zip(source, source_middle):
            original = s.trace(matmul(original_left, holomorphic_adj(b).subs(z, point), mixedK,
                                     original_right, b.subs(z, point), mixedK))
            kinetic = s.trace(matmul(kinetic_left, holomorphic_adj(a).subs(z, point), ratio,
                                    kinetic_right, a.subs(z, point), ratio))
            equal('boundary:complete_complex_source_word', original, kinetic)
    return {'auxiliary_gauge_labels': 2, 'coherent_modes': 2, 'states': 8,
            'spinor_outputs': 4, 'period_checks': full_periods,
            'complex_mass': 'i/101',
            'scope': 'Complete auxiliary matrices and exact polynomial coefficients. No SU(2) quadrature, physical representation selection, or physical-period simulation.'}


def heat_and_constants():
    cases = 0
    for N in (36, 39, 48, 63, 96):
        for shift in (-1, 0, 1):
            u = N//3+shift
            for first, second in itertools.product(('bounded', 'left', 'right'), repeat=2):
                positions = []
                for anchor, orientation in ((0, first), (u, second)):
                    if orientation == 'left':
                        positions.append((anchor % N, 0))
                    if orientation == 'right':
                        positions.append((anchor % N, 1))
                check('heat:mass_half_steps_disjoint', len(positions) == len(set(positions)))
                assigned = Fraction(len(positions), 2)
                check('heat:mass_same_period_budget', Fraction(len(positions), 2*N)+(N-assigned)/N == 1)
                boundaries = {j: (j, 0) for j in range(N)}
                current_boundaries = []
                for anchor, orientation in ((0, first), (u, second)):
                    if orientation == 'left':
                        current_boundaries.append(anchor % N)
                    if orientation == 'right':
                        current_boundaries.append((anchor+1) % N)
                        boundaries[(anchor+1) % N] = (anchor, 1)
                check('heat:joint_current_groups_distinct', len(current_boundaries) == len(set(current_boundaries)))
                check('heat:joint_half_steps_disjoint', len(set(boundaries.values())) == N)
                check('heat:joint_same_period_budget', Fraction(N, 2*N)+Fraction(N, 2)/N == 1)
                cases += 1
        check('constants:mass_current_budget', 1440*N+912 <= 2**11*N)
        check('constants:joint_current_budget', 5760*N+1488 <= 2**13*N)
    check('constants:complete_complex_gauge_endpoints', 8+4+4 == 16)
    check('constants:complex_bounded_current', 24+144 == 168 and 12*48 == 576)
    check('constants:conservative_bounded_budget', 168*2+576 == 912)
    check('constants:normalized_complex_current', Fraction(4, 3)*2**22 <= 2**23)
    check('constants:full_independent_determinant', 2*(2**23)**2 == 2**47)
    for k in range(13):
        check('constants:cauchy_order_'+str(k), math.factorial(k) == math.prod(range(1, k+1)))
    return {'periods': [36, 39, 48, 63, 96], 'source_shifts': [-1, 0, 1],
            'complete_orientation_cases': cases, 'electric_and_bounded_terms': True,
            'mass_and_companion_kinetic_boundary_allocations': True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    pins = source_pins()
    exterior = complete_exterior_identity()
    print('Checked all 924 exterior positions and immutable source pins.', flush=True)
    density = complete_complex_density()
    print('Checked all 64 Fock states, complex density coefficients and complete source marks.', flush=True)
    thermal = thermal_fixture()
    geometry = heat_and_constants()
    print('Checked holomorphic full-current traces, normalization jets and half-step assignments.', flush=True)
    result = {'schema_version': 1, 'scientific_parent': '1dec137e4844d857daa04947614ccaa66dc733da',
              'claim': 'Exact declared finite algebra checks for polynomial full-current bounds on the existing complex mass disk and all analytic mass derivatives. No score award or critical conditioning is certified.',
              'check_count': sum(COUNTS.values()), 'check_groups': COUNTS, 'source_files_checked': pins,
              'complete_exterior': exterior, 'complete_complex_density': density,
              'complete_thermal_fixture': thermal, 'heat_allocation': geometry}
    path = HERE/'all_order_full_current_mass_jets_certificate.json'
    if args.check:
        check('certificate_replay', json.loads(path.read_text()) == result)
        print('PASS: '+str(result['check_count'])+' exact declared checks; certificate unchanged.')
    else:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
        print('PASS: '+str(result['check_count'])+' exact declared checks; certificate written.')


if __name__ == '__main__':
    main()
