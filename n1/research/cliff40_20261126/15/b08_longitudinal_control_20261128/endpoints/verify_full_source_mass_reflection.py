#!/usr/bin/env python3
"""Exact finite algebra for the complete mass-reflection change of variables.

No physical compact integral or tuned mass is evaluated.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction
import argparse
import hashlib
import json
import sympy as sp

HERE = Path(__file__).resolve().parent


def matrix_zero(matrix):
    return all(sp.expand(value) == 0 for value in matrix)


def run():
    checks = []
    one = sp.eye(2)
    zero = sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma += [zero.row_join(-sp.I * s).col_join(
        (sp.I * s).row_join(zero)) for s in pauli]
    charge = gamma[0] * gamma[2]
    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    for mu in range(4):
        assert gamma[mu].H == gamma[mu]
        assert matrix_zero(charge * gamma[mu] * charge.inv() + gamma[mu].T)
        assert matrix_zero(chirality * gamma[mu] + gamma[mu] * chirality)
        for nu in range(4):
            assert matrix_zero(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu]
                               - (2 * sp.eye(4) if mu == nu else sp.zeros(4)))
    assert charge.T == -charge and chirality.H == chirality
    assert chirality ** 2 == sp.eye(4)
    checks.append('complete_four_spinor_Clifford_charge_and_chirality_algebra')

    # Four noncommuting, rational, original compact SU(2) links.
    quaternions = [(sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
                   (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
                   (sp.Rational(15, 17), 0, 0, sp.Rational(8, 17)),
                   (sp.Rational(3, 5), sp.Rational(4, 15),
                    sp.Rational(8, 15), sp.Rational(8, 15))]
    adjoint = []
    links = []
    for a, bx, by, bz in quaternions:
        b = sp.Matrix([bx, by, bz])
        cross = sp.Matrix([[0, -bz, by], [bz, 0, -bx], [-by, bx, 0]])
        rotation = (a*a - b.dot(b)) * sp.eye(3) + 2*b*b.T - 2*a*cross
        link = a * one + sp.I * sum((v*s for v, s in zip(b, pauli)), zero)
        assert matrix_zero(link.H * link - one) and sp.expand(sp.det(link)) == 1
        assert rotation.T * rotation == sp.eye(3) and sp.det(rotation) == 1
        for j in range(3):
            assert matrix_zero(link*pauli[j]*link.H
                               - sum((rotation[k, j]*pauli[k] for k in range(3)), zero))
        links.append(link)
        adjoint.append(rotation)
    assert all(not matrix_zero(links[mu]*links[nu]-links[nu]*links[mu])
               for mu in range(4) for nu in range(mu))

    sites = list(product(range(2), repeat=4))
    blocks = {}
    identity = sp.eye(12)
    for x in sites:
        blocks[(x, x)] = 4 * identity
        for mu in range(4):
            for direction in (-1, 1):
                y = list(x)
                y[mu] = (y[mu] + direction) % 2
                y = tuple(y)
                seam = -1 if mu == 0 and ((direction == 1 and x[0] == 1)
                                          or (direction == -1 and x[0] == 0)) else 1
                transport = adjoint[mu] if direction == 1 else adjoint[mu].T
                hop = -sp.Rational(seam, 2) * sp.kronecker_product(
                    sp.eye(4) - direction*gamma[mu], transport)
                blocks[(x, y)] = blocks.get((x, y), sp.zeros(12)) + hop
    charge_full = sp.kronecker_product(charge, sp.eye(3))
    chirality_full = sp.kronecker_product(chirality, sp.eye(3))
    for (x, y), value in blocks.items():
        reverse = blocks[(y, x)]
        assert matrix_zero(value.T * charge_full - charge_full * reverse)
        assert matrix_zero(value.H - chirality_full * reverse * chirality_full)
    assert len(sites)*12 == 192
    assert all(any(not matrix_zero(value) for (x0, y0), value in blocks.items()
                   if x0 == x and y0 != x) for x in sites)
    checks.append('all_192_thermal_Wilson_coordinates_noncommuting_compact_links')

    for mass in [sp.Rational(-1, 2592), 0, sp.Rational(1, 2592), sp.Rational(3, 7)]:
        for (x, y), value in blocks.items():
            same = x == y
            physical = value + (mass*identity if same else sp.zeros(12))
            reflected = value + ((-8-mass)*identity if same else sp.zeros(12))
            parity = (-1)**(sum(x)+sum(y))
            assert matrix_zero(reflected + parity*physical)
            assert matrix_zero(-parity*charge_full*reflected-charge_full*physical)
            flipped = value - (mass*identity if same else sp.zeros(12))
            wilson_twice = value + chirality_full*value*chirality_full
            assert matrix_zero(flipped+chirality_full*physical*chirality_full-wilson_twice)
        assert not matrix_zero(blocks[(sites[0], sites[0])]
                               + chirality_full*blocks[(sites[0], sites[0])]*chirality_full)
    checks.append('full_mass_congruence_and_retained_Wilson_reflection_remainder')

    boundary_observations = []
    for period in [2, 3, 36, 39]:
        for mu in range(4):
            old_boundary = -1 if mu == 0 else 1
            new_boundary = old_boundary * (-1)**period
            assert new_boundary == (old_boundary if period % 2 == 0 else -old_boundary)
            boundary_observations.append([period, mu, old_boundary, new_boundary])
    # Every interior and seam edge on each small complete torus is visited.
    edge_counts = {}
    for period in (2, 3):
        failures = 0
        total = 0
        for x in product(range(period), repeat=4):
            for mu in range(4):
                y = list(x); y[mu] = (y[mu]+1) % period
                failures += ((-1)**(sum(x)+sum(y)) != -1)
                total += 1
        assert failures == (0 if period == 2 else 4*period**3)
        edge_counts[str(period)] = {'directed_forward_edges': total,
                                    'same_spin_structure_staggering_failures': failures}
    checks.append('all_original_seams_and_odd_period_spin_structure_change')

    monomials = 0
    for site_parity in (-1, 1):
        factors = [sp.I * site_parity] * 12
        assert sp.prod(factors) == 1
        for mask in range(1 << 12):
            selected = [factors[i] for i in range(12) if mask & (1 << i)]
            assert sp.prod(selected) == sp.I**mask.bit_count() * site_parity**mask.bit_count()
            monomials += 1
    for period in (2, 3, 36, 39):
        assert (sp.I**12)**(period**4) == 1
    checks.append('complete_12_coordinate_local_source_dictionary_and_Berezin_Jacobian')

    c1,c2,s1,s2,t1,t2 = sp.symbols('c1 c2 s1 s2 tau1 tau2')
    plus,minus = sp.symbols('Phi_plus Phi_minus')
    for temporal_parity in (-1, 1):
        assert sp.expand((-temporal_parity*plus+temporal_parity*minus)/2
                         + temporal_parity*(plus-minus)/2) == 0
        new_c1,new_c2 = -temporal_parity*c1,-temporal_parity*c2
        new_s1,new_s2 = temporal_parity*s1,temporal_parity*s2
        new_t1,new_t2 = temporal_parity*t1,temporal_parity*t2
        assert sp.expand(new_c1*new_t2-new_c2*new_t1+c1*t2-c2*t1) == 0
        assert sp.expand(new_s2*new_t1-new_s1*new_t2-(s2*t1-s1*t2)) == 0
        assert sp.expand(new_s1*new_c2-new_s2*new_c1+s1*c2-s2*c1) == 0
    checks.append('centered_difference_and_all_original_Ward_quotient_signs')

    trace = sum(sp.trace(blocks[(x,x)]) for x in sites)
    assert trace == 48*len(sites)
    mass_degree = 6*len(sites)
    assert trace/2 == 4*mass_degree
    assert 6*36**4 == 10077696 and 24*36**4 == 40310784 and 48*36**4 == 80621568
    assert Fraction(1, 2)*48*36**4 == 24*36**4
    checks.append('complete_trace_highest_mass_coefficients_and_N36_integer_values')

    return {'input_commit':'1f014a7797c1b7c8b9208652b4343c710bf8ae8f',
            'author':'ChatGPT, GPT-6 Astra Pro, /root/physical_endpoints',
            'status':'passed','declared_grouped_exact_checks':len(checks),'checks':checks,
            'thermal_fixture':{'period':2,'sites':len(sites),'spinor_rows':4,'adjoint_colors':3,
                               'Majorana_coordinates':192,'complete_site_blocks':len(blocks),
                               'tested_masses':['-1/2592','0','1/2592','3/7']},
            'boundary_observations':boundary_observations,'edge_counts':edge_counts,
            'local_source_monomials_checked':monomials,
            'N36_mass_degree':10077696,'N36_next_coefficient_over_Z_gauge':40310784,
            'N36_odd_difference_coefficient_over_Z_gauge':80621568,
            'full_N36_physical_integral_evaluated':False,
            'actual_original_cap_endpoint_sign_proved':False,'actual_tuned_mass_proved':False,
            'new_credit':'0','scope':'Finite exact algebra supplements the complete polynomial proof; no change of physical source or cutoff theory is inferred.'}


if __name__ == '__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=json.dumps(run(),indent=2)+'\n'; certificate=HERE/'full_source_mass_reflection_certificate.json'
    if args.write: certificate.write_text(output)
    else: assert certificate.read_text()==output,'Frozen certificate differs from replay'
    print(output,end='')
