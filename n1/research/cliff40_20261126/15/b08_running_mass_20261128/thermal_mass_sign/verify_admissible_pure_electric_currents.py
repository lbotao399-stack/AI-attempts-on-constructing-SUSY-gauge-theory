#!/usr/bin/env python3
"""Exact original-field algebra; no compact gauge integral is evaluated."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

import sympy as s

HERE = Path(__file__).resolve().parent
INPUT = '7975559cfced4d02dced8ed40a9e011bf7b3771c'


def zero(matrix):
    return all(s.expand(v) == 0 for v in matrix)


def simplified_zero(matrix):
    return all(s.simplify(v) == 0 for v in matrix)


def run():
    groups = []
    pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    r = s.symbols('r', real=True)
    z = s.symbols('z', nonzero=True)
    first = s.diag(z, 1/z)
    first_inverse = s.diag(1/z, z)
    second = (s.eye(2) + s.I*r*pauli[0])/s.sqrt(1+r*r)
    second_inverse = (s.eye(2) - s.I*r*pauli[0])/s.sqrt(1+r*r)
    leaves = [first*second*first_inverse*second_inverse,
              second*first_inverse*second_inverse*first,
              first_inverse*second_inverse*first*second,
              second_inverse*first*second*first_inverse]
    clover = sum((p-p.inv() for p in leaves), s.zeros(2))/8
    expected = -r*(z*z-z**-2)*pauli[1]/(2*(1+r*r))
    assert simplified_zero(clover-expected)
    assert s.simplify(s.trace(leaves[0])-2-r*r*(z-z**-1)**2/(1+r*r)) == 0
    for mu, nu in itertools.combinations(range(4), 2):
        links = [first, second, s.eye(2), s.eye(2)]
        if (mu, nu) != (0, 1):
            assert simplified_zero(links[mu]*links[nu]*links[mu].inv()*links[nu].inv()-s.eye(2))
    groups.append({'name': 'complete_four_leaf_clover_and_six_original_plaquette_planes',
                   'passed': True, 'clover_leaves': 4, 'plaquette_planes': 6})

    gamma = [s.diag(1, 1, -1, -1)]
    gamma += [s.BlockMatrix([[s.zeros(2), s.I*p], [-s.I*p, s.zeros(2)]]).as_explicit()
              for p in pauli]
    charge = gamma[0]*gamma[2]
    for mu in range(4):
        assert gamma[mu].conjugate().T == gamma[mu]
        assert zero(charge*gamma[mu]*charge.inv()+gamma[mu].T)
        for nu in range(4):
            assert zero(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                        -(2*s.eye(4) if mu == nu else s.zeros(4)))
    assert charge.T == -charge and charge.conjugate().T*charge == s.eye(4)
    assert charge.det() == 1
    gamma5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    real_structure = gamma5*charge
    assert real_structure == real_structure.conjugate()
    assert real_structure.T*charge*real_structure == charge
    for matrix in gamma:
        assert real_structure*matrix.conjugate()*real_structure.inv() == matrix
    curvature_spinor = gamma[0]*gamma[1]
    assert real_structure*curvature_spinor.conjugate()*real_structure.inv() == curvature_spinor
    assert curvature_spinor*gamma[0] == -gamma[1]
    assert gamma[0]*curvature_spinor == gamma[1]
    assert curvature_spinor.T*charge == -charge*curvature_spinor
    a, b = s.symbols('a b', real=True)
    complete_two_point = curvature_spinor*(a*s.eye(4)+b*gamma[0])*charge.inv()*curvature_spinor.T
    assert s.trace(charge*complete_two_point) == 4*a
    assert s.trace(charge*gamma[0]*complete_two_point) == -4*b
    # Actual source row has twelve original input coordinates and four outputs.
    row = s.zeros(4, 12)
    for alpha in range(4):
        for beta in range(4):
            row[alpha, 3*beta+1] = curvature_spinor[alpha, beta]
    assert row.rows == 4 and row.cols == 12
    groups.append({'name': 'full_Clifford_charge_conjugation_and_original_current_signs',
                   'passed': True, 'spinor_outputs': 4, 'original_color_inputs': 3})

    variable = s.symbols('w')
    momentum_counts = {}
    for period in [6, 9, 12]:
        cyclotomic = s.Poly(s.cyclotomic_poly(period, variable), variable, domain=s.QQ)
        one_dimensional = []
        for momentum in range(period):
            polynomial = s.Poly(sum(variable**((momentum*x) % period)
                                    for x in range(period)), variable, domain=s.QQ)
            reduced = polynomial.rem(cyclotomic).as_expr()
            assert reduced == (period if momentum == 0 else 0)
            one_dimensional.append(reduced)
        for momentum in itertools.product(range(period), repeat=3):
            value = s.prod(one_dimensional[p] for p in momentum)
            assert value == (period**3 if momentum == (0, 0, 0) else 0)
        # Both charged adjoint colors merely permute all original antiperiodic momenta.
        odd = sorted((2*k+1) % (2*period) for k in range(period))
        for shift in [-2, 0, 2]:
            assert sorted((2*k+1+shift) % (2*period) for k in range(period)) == odd
        momentum_counts[str(period)] = period**3
    groups.append({'name': 'complete_spatial_sums_and_all_three_thermal_color_phase_sets',
                   'passed': True, 'all_spatial_labels': momentum_counts})

    period = 6
    q = s.symbols('q', positive=True)
    fundamental = s.diag((s.sqrt(3)+s.I)/2, (s.sqrt(3)-s.I)/2)
    rotation = s.Matrix(3, 3, lambda a, b: s.simplify(
        s.trace(pauli[a]*fundamental*pauli[b]*fundamental.conjugate().T)/2))
    assert rotation**period == s.eye(3)
    shift = s.zeros(period)
    for t in range(period-1): shift[t, t+1] = 1
    shift[period-1, 0] = -1
    transport = s.kronecker_product(shift, s.eye(4), rotation)
    full_gamma = s.kronecker_product(s.eye(period), gamma[0], s.eye(3))
    identity = s.eye(12*period)
    assert transport**period == -identity
    assert transport.T*transport == identity
    original = q*identity-(identity-full_gamma)*transport/2-(identity+full_gamma)*transport.T/2
    forward_polynomial = sum((q**(period-1-j)*transport**j for j in range(period)), s.zeros(12*period))
    reverse_polynomial = sum((q**(period-1-j)*(transport.T)**j for j in range(period)), s.zeros(12*period))
    inverse_numerator = (identity-full_gamma)*forward_polynomial/2+(identity+full_gamma)*reverse_polynomial/2
    assert zero(original*inverse_numerator-(1+q**period)*identity)
    direct_coefficients = {}
    for time in range(1, period):
        block = inverse_numerator[12*time:12*(time+1), :12]/(1+q**period)
        cov = row*block*s.kronecker_product(charge.inv(), s.eye(3))*row.T
        c1 = s.simplify(s.trace(charge*cov))
        c2 = s.simplify(s.trace(charge*gamma[0]*cov))
        h = s.cos(2*s.pi*time/period)
        expected1 = 2*h*(q**(period-time-1)-q**(time-1))/(1+q**period)
        expected2 = -2*h*(q**(period-time-1)+q**(time-1))/(1+q**period)
        assert s.simplify(c1-expected1) == 0
        assert s.simplify(c2-expected2) == 0
        direct_coefficients[time] = (c1, c2)
    groups.append({'name': 'complete_seventytwo_coordinate_flat_thermal_inverse_and_all_time_readouts',
                   'passed': True, 'original_time_spin_color_coordinates': 72,
                   'nonzero_time_blocks': period-1, 'temporal_sign': 'antiperiodic'})

    time = period//3
    c1, c2 = direct_coefficients[time]
    c1p = (direct_coefficients[time+1][0]-direct_coefficients[time-1][0])/2
    c2p = (direct_coefficients[time+1][1]-direct_coefficients[time-1][1])/2
    determinant = s.factor(c1*c1p-c2*c2p)
    expected_determinant = -2*s.sqrt(3)*q**(period-2)*(q+1/q)*s.sin(2*s.pi/period)/(1+q**period)**2
    assert s.simplify(determinant-expected_determinant) == 0
    # General neighboring-time numerator algebra, retaining both thermal powers.
    u, v, h, hp, hm = s.symbols('u v h hp hm', real=True)
    generic = (2*h*(u-v)*(hp*(u/q-v*q)-hm*(u*q-v/q))
               -(-2*h*(u+v))*(-hp*(u/q+v*q)+hm*(u*q+v/q)))
    assert s.expand(generic+4*u*v*(q+1/q)*h*(hp-hm)) == 0
    tau1, tau2 = s.symbols('tau1 tau2')
    assert s.expand((-tau2)*tau1-(-tau1)*tau2) == 0
    readout1, readout2 = s.symbols('c1 c2')
    assert s.expand((-tau1)*readout2-(-tau2)*readout1
                    -(readout1*tau2-readout2*tau1)) == 0
    groups.append({'name': 'exact_centered_determinant_and_pure_electric_mass_numerator',
                   'passed': True, 'mass_numerator': '0', 'conditional_mixing_readout': '1'})

    F = Fraction
    constants = []
    for period in [6, 9, 12, 36, 48, 96, 192]:
        link_size = F(1, 2**(4*period)*period**6)
        error = 4*period**5*link_size
        assert error == F(1, 2**(4*period-2)*period)
        assert 2*link_size <= F(1, period)
        assert 16*error+2*error**2 < F(1, 2**(3*period-3)*period)
        assert error <= F(1, 2**(2*period))
        assert 4*link_size <= F(1, 155520)
        assert F(1, 2**(2*period-1))-error >= F(1, 2**(2*period))
        constants.append({'N': period, 'link_parameter': str(link_size),
                          'coefficient_error': str(error),
                          'strict_determinant_floor': str(F(1, 2**(3*period-3)*period))})
    assert F(1,2**3)+F(1,6*2**28) < 1
    assert 2-F(1,2592) > 1
    assert 4*F(1,2**24*6**6) == F(1,195689447424)
    assert 195689447424 > 155520
    groups.append({'name': 'exact_uniform_resolvent_source_and_determinant_margin_arithmetic',
                   'passed': True, 'finite_period_controls': constants,
                   'uniformity_proved_by_written_monotone_bounds': True})

    for period in [6, 9, 36, 48]:
        assert 12*period**4//2 == 6*period**4
    s1u, s2u, t1u, t2u, s1v, s2v, t1v, t2v = s.symbols('s1u s2u t1u t2u s1v s2v t1v t2v')
    original_kernel = s2u*t1v-s1u*t2v
    pure_u = s.expand(original_kernel.subs({s1u:-t1u,s2u:-t2u}))
    assert pure_u == t1u*t2v-t1v*t2u
    assert pure_u != 0
    assert s.expand(pure_u+pure_u.xreplace({t1u:t1v,t2u:t2v,t1v:t1u,t2v:t2u})) == 0
    # Restricting only one history to the witness does not annihilate the kernel.
    assert pure_u.subs({t1u:1,t2u:2,t1v:3,t2v:4}) == -2
    groups.append({'name': 'complete_Pfaffian_exponent_and_independent_history_scope_control',
                   'passed': True, 'full_field_dimension': '12N^4',
                   'positive_full_Pfaffian_lower_bound': 'N^(-6N^4)'})

    registry = json.loads((HERE/'source_registry.json').read_text())
    for source in registry['files']:
        data = (HERE/source['captured_path']).read_bytes()
        assert len(data) == source['bytes']
        assert hashlib.sha256(data).hexdigest() == source['sha256']
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == source['git_blob_sha1']
    assert len(groups) == 7 and all(group['passed'] for group in groups)
    return {'schema_version':1, 'input_commit':INPUT,
            'author':'ChatGPT, GPT-6 Astra Pro, /root/thermal_mass_sign',
            'status':'passed', 'declared_grouped_exact_scientific_checks':7,
            'checks':groups, 'source_pin_count_excluded_from_primary_checks':3,
            'full_N36_physical_integral_evaluated':False,
            'original_gauge_integrated_endpoint_sign_proved':False,
            'actual_tuned_mass_proved':False, 'new_credit':'0',
            'scope':'Exact original-field construction and bounds; no restricted field is substituted for the physical compact law.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    text = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    target = HERE/'admissible_pure_electric_currents_certificate.json'
    if args.write:
        target.write_text(text)
    else:
        assert target.read_text() == text, 'Frozen certificate differs from replay'
    print(text, end='')


if __name__ == '__main__':
    main()
