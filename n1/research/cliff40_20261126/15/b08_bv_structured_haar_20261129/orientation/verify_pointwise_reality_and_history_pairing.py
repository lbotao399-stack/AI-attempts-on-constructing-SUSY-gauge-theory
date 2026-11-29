#!/usr/bin/env python3
"""Exact full-spinor and Haar tensor checks; no physical endpoint is evaluated."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
COUNT = 0


def require(condition):
    global COUNT
    COUNT += 1
    assert bool(condition)


def equal(first, second):
    if isinstance(first, sp.MatrixBase):
        require(first.shape == second.shape)
        require(all(sp.expand(x) == 0 for x in first-second))
    else:
        require(sp.expand(first-second) == 0)


def clifford_checks():
    pauli = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
    zero = sp.zeros(2)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        zero.row_join(sp.I*p).col_join((-sp.I*p).row_join(zero))
        for p in pauli)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    change = gamma[1]*gamma[3]
    equal(change.conjugate(), change)
    equal(change*change, -sp.eye(4))
    equal(change.det(), 1)
    equal(change.T*charge*change, charge)
    equal(change*gamma[0]-gamma[0]*change, sp.zeros(4))
    for item in gamma:
        equal(change*item.conjugate()*change.inv(), item)
    for matrix in (charge, charge*gamma[0]):
        equal(change.T*matrix*change, matrix)
    for first, second in itertools.combinations(range(4), 2):
        curvature = gamma[first]*gamma[second]
        equal(change*curvature.conjugate()*change.inv(), curvature)
        for mu in range(4):
            equal(change*(curvature*gamma[mu]).conjugate()*change.inv(),
                  curvature*gamma[mu])

    color = sp.eye(3)
    full_change = sp.kronecker_product(change, color)
    full_charge = sp.kronecker_product(charge, color)
    mass = sp.Symbol('m', real=True)
    equal(full_change.T*(mass*full_charge).conjugate()*full_change,
          mass*full_charge)
    real_color = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f'r{i}{j}', real=True))
    for mu, seam in itertools.product(range(4), (-1, 1)):
        forward = -seam*sp.kronecker_product((sp.eye(4)-gamma[mu])/2, real_color)
        backward = -seam*sp.kronecker_product((sp.eye(4)+gamma[mu])/2, real_color.T)
        wilson = ((4+mass)*sp.eye(12)).row_join(forward).col_join(
            backward.row_join((4+mass)*sp.eye(12)))
        both_change = sp.diag(full_change, full_change)
        both_charge = sp.diag(full_charge, full_charge)
        equal(both_change*wilson.conjugate()*both_change.inv(), wilson)
        equal((both_charge*wilson).T, -both_charge*wilson)
        equal(both_change.T*(both_charge*wilson).conjugate()*both_change,
              both_charge*wilson)
        tangent = wilson.diff(real_color[1, 2])
        equal(both_change.T*(both_charge*tangent).conjugate()*both_change,
              both_charge*tangent)

    # Complete four-output/three-color row, with every curvature plane present.
    row = sp.zeros(4, 12)
    for first, second in itertools.combinations(range(4), 2):
        coefficients = sp.Matrix([[sp.Rational(1+first+2*second+a, 7+a)
                                   for a in range(3)]])
        row += sp.kronecker_product(gamma[first]*gamma[second], coefficients)
    equal(change*row.conjugate()*full_change.inv(), row)
    equal(change*(gamma[0]*row).conjugate()*full_change.inv(), gamma[0]*row)
    # The two output contraction matrices are fixed without changing any link.
    equal(full_change.det(), 1)
    return {'groups': 1, 'complete_spinor_outputs': 4, 'adjoint_colors': 3,
            'curvature_planes': 6, 'hopping_seam_cases': 8,
            'gauge_or_time_substitution': False}


def haar_moment(exponents):
    if any(x % 2 for x in exponents):
        return sp.Rational(0)
    half = tuple(x//2 for x in exponents)
    total = sum(half)
    return sp.Rational(math.prod(math.factorial(2*x) for x in half),
                       4**total*math.prod(math.factorial(x) for x in half)
                       *math.factorial(total+1))


def integrate(polynomial, coordinates):
    result = 0
    for exponents, coefficient in sp.Poly(sp.expand(polynomial), *coordinates).terms():
        value = coefficient
        for start in range(0, len(coordinates), 4):
            value *= haar_moment(exponents[start:start+4])
        result += value
    return sp.factor(result)


def text_matrix(matrix):
    return [[str(x) for x in row] for row in matrix.tolist()]


def tensor_checks():
    first = sp.symbols('q0:4', real=True)
    second = sp.symbols('u0:4', real=True)
    q0, q1, q2, q3 = first
    c1 = q0+q1**2
    c2 = 2+q0**2+q2
    tau1 = 1+q0*q1+q2**2
    tau2 = q0+q1+q2*q3
    dc1 = 3*q0+q2**2-q1*q3
    dc2 = q1+2*q3**2-q0*q2
    s1 = dc2-2*tau1
    s2 = dc1-2*tau2
    fields = (s2, s1, c1, c2, tau1, tau2)
    names = ('s2', 's1', 'c1', 'c2', 'tau1', 'tau2')
    gram = sp.Matrix(6, 6, lambda i,j: integrate(fields[i]*fields[j], first))
    require(gram.is_positive_definite)
    sub = dict(zip(first, second))
    swapped = lambda value: value.xreplace(sub)
    numerator = s2*swapped(tau1)-s1*swapped(tau2)
    determinant = c1*swapped(tau2)-c2*swapped(tau1)
    exchange = dict(zip(first+second, second+first))
    original = (numerator, determinant)
    paired = tuple(sp.expand((value+value.xreplace(exchange))/2) for value in original)
    difference = tuple(sp.expand((value-value.xreplace(exchange))/2) for value in original)
    equal(paired[0], (dc1*swapped(tau1)+swapped(dc1)*tau1
                      -dc2*swapped(tau2)-swapped(dc2)*tau2)/2)
    all_coordinates = first+second
    original_gram = sp.Matrix(2, 2, lambda i,j: integrate(original[i]*original[j], all_coordinates))
    paired_gram = sp.Matrix(2, 2, lambda i,j: integrate(paired[i]*paired[j], all_coordinates))
    difference_gram = sp.Matrix(2, 2, lambda i,j: integrate(difference[i]*difference[j], all_coordinates))
    for a,b in itertools.product(paired,difference):
        equal(integrate(a*b, all_coordinates), 0)
    equal(original_gram, paired_gram+difference_gram)
    require(paired_gram.is_positive_definite)
    require(difference_gram.is_positive_definite)
    direct_original = sp.Matrix([
        [gram[0,0]*gram[4,4]+gram[1,1]*gram[5,5]-2*gram[0,1]*gram[4,5],
         gram[0,2]*gram[4,5]-gram[0,3]*gram[4,4]-gram[1,2]*gram[5,5]+gram[1,3]*gram[4,5]],
        [gram[0,2]*gram[4,5]-gram[0,3]*gram[4,4]-gram[1,2]*gram[5,5]+gram[1,3]*gram[4,5],
         gram[2,2]*gram[5,5]+gram[3,3]*gram[4,4]-2*gram[2,3]*gram[4,5]]])
    direct_exchange = sp.Matrix([
        [gram[0,4]**2+gram[1,5]**2-2*gram[0,5]*gram[1,4],
         gram[0,5]*gram[2,4]-gram[0,4]*gram[3,4]-gram[1,5]*gram[2,5]+gram[1,4]*gram[3,5]],
        [gram[0,5]*gram[2,4]-gram[0,4]*gram[3,4]-gram[1,5]*gram[2,5]+gram[1,4]*gram[3,5],
         gram[2,5]**2+gram[3,4]**2-2*gram[2,4]*gram[3,5]]])
    equal(direct_original, original_gram)
    equal((direct_original+direct_exchange)/2, paired_gram)
    equal((direct_original-direct_exchange)/2, difference_gram)
    weight = 1+q0/2
    small_weight = sp.Rational(1, 2)
    weight_difference = weight*swapped(weight)-small_weight**2
    equal(integrate(weight_difference, all_coordinates), sp.Rational(3,4))
    # The exact interval bounds are 1/2<=weight<=3/2 and 0<=difference<=2.
    errors = sp.Matrix([integrate(weight_difference*x, all_coordinates) for x in original])
    paired_errors = sp.Matrix([integrate(weight_difference*x, all_coordinates) for x in paired])
    equal(errors, paired_errors)
    exact_current = integrate(weight*c2, first)
    equal(exact_current, sp.Rational(9,4))
    equal(errors, sp.Matrix([sp.Rational(41,64), -sp.Rational(33,16)]))
    require((sp.Rational(3,2)*paired_gram-errors*errors.T).is_positive_definite)
    exact_centers = sp.Matrix([integrate(weight*swapped(weight)*x, all_coordinates) for x in original])
    equal(exact_centers, sp.Matrix([sp.Rational(23,32), -sp.Rational(177,64)]))
    normalized_errors = errors/exact_current**2
    equal(normalized_errors, sp.Matrix([sp.Rational(41,324), -sp.Rational(11,27)]))
    original_pairs = {(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),
                      (0,1),(2,3),(4,5),(0,2),(0,3),(1,2),(1,3)}
    additional_pairs = {(i,j) for i in range(4) for j in (4,5)}
    require(len(original_pairs) == 13)
    require(len(additional_pairs) == 8)
    require(not original_pairs.intersection(additional_pairs))
    require(len(original_pairs | additional_pairs) == 21)
    return {'groups': 2, 'scope': 'auxiliary polynomial Haar check, not Wilson or endpoint data',
            'original_bilinears': {f'{names[i]} {names[j]}': str(gram[i,j])
                                  for i,j in sorted(original_pairs)},
            'additional_bilinears': {f'{names[i]} {names[j]}': str(gram[i,j])
                                    for i,j in sorted(additional_pairs)},
            'original_gram': text_matrix(original_gram),
            'paired_gram': text_matrix(paired_gram),
            'difference_gram': text_matrix(difference_gram),
            'auxiliary_exact_centers': [str(x) for x in exact_centers],
            'auxiliary_actual_current': str(exact_current),
            'auxiliary_normalized_errors': [str(x) for x in normalized_errors],
            'complete_original_period_N_calculations': 0}


def center_charge_checks():
    # Four independent full SU(2) variables encode distinct geometric
    # probe, electric, shifted-spatial and central-spatial center charges.
    coordinates = sp.symbols('v0:16', real=True)
    probe, electric, shifted, central = tuple(coordinates[4*i:4*i+4] for i in range(4))
    tau1 = probe[0]*electric[0]
    tau2 = probe[0]*electric[0]*(1+2*electric[1]**2)
    magnetic1 = probe[0]*shifted[0]
    magnetic2 = probe[0]*shifted[0]*(2+shifted[1]**2)
    c1 = probe[0]*(electric[0]*(1+electric[1]**2)+central[0])
    c2 = probe[0]*(2*electric[0]*(1+electric[2]**2)
                   +3*central[0]*(1+central[1]**2))
    s1, s2 = magnetic1-tau1, magnetic2-tau2
    fields = (s2, s1, c1, c2, tau1, tau2)
    gram = sp.Matrix(6, 6, lambda i,j: integrate(fields[i]*fields[j], coordinates))
    for magnetic in (magnetic1, magnetic2):
        for field in (tau1,tau2,c1,c2):
            equal(integrate(magnetic*field, coordinates), 0)
    for i,j in itertools.product(range(2),range(2)):
        # s order is s2,s1 while tau order is tau1,tau2.
        equal(gram[i,4+j], -gram[5-i,4+j])
        equal(gram[i,2+j], -gram[5-i,2+j])
    for field in fields:
        equal(field.xreplace({x:-x for x in probe}), -field)
    for magnetic in (magnetic1,magnetic2):
        equal(magnetic.xreplace({x:-x for x in shifted}), -magnetic)
        equal(magnetic.xreplace({x:-x for x in electric}), magnetic)
        equal(magnetic.xreplace({x:-x for x in central}), magnetic)
    original = sp.Matrix([
        [gram[0,0]*gram[4,4]+gram[1,1]*gram[5,5]-2*gram[0,1]*gram[4,5],
         gram[0,2]*gram[4,5]-gram[0,3]*gram[4,4]-gram[1,2]*gram[5,5]+gram[1,3]*gram[4,5]],
        [gram[0,2]*gram[4,5]-gram[0,3]*gram[4,4]-gram[1,2]*gram[5,5]+gram[1,3]*gram[4,5],
         gram[2,2]*gram[5,5]+gram[3,3]*gram[4,4]-2*gram[2,3]*gram[4,5]]])
    exchange = sp.Matrix([
        [gram[0,4]**2+gram[1,5]**2-2*gram[0,5]*gram[1,4],
         gram[0,5]*gram[2,4]-gram[0,4]*gram[3,4]-gram[1,5]*gram[2,5]+gram[1,4]*gram[3,5]],
        [gram[0,5]*gram[2,4]-gram[0,4]*gram[3,4]-gram[1,5]*gram[2,5]+gram[1,4]*gram[3,5],
         gram[2,5]**2+gram[3,4]**2-2*gram[2,4]*gram[3,5]]])
    closed = sp.diag(original[0,0]/2+gram[4,5]**2-gram[4,4]*gram[5,5],
                     (original[1,1]+gram[0,2]**2+gram[1,3]**2
                      -2*gram[1,2]*gram[0,3])/2)
    equal((original+exchange)/2, closed)
    require(original[0,1] != 0)
    equal(exchange[0,1], -original[0,1])
    require(closed.is_positive_definite)
    require((original-closed).is_positive_definite)
    require(original[0,0] >= 2*closed[0,0])
    return {'groups': 1,
            'scope': 'auxiliary center-charge Haar fixture; not the physical Wilson center',
            'complete_auxiliary_SU2_variables': 4,
            'original_gram': text_matrix(original),
            'exchange_gram': text_matrix(exchange),
            'paired_gram_from_original_thirteen': text_matrix(closed),
            'additional_physical_bilinears_required': 0,
            'physical_endpoint_calculations': 0}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-certificate', action='store_true')
    args = parser.parse_args()
    result = {'input_head': '0325a3c896573496f97788d120467392999c42d0',
              'proof_sha256': hashlib.sha256((HERE/'pointwise_reality_and_history_pairing.md').read_bytes()).hexdigest(),
              'full_spinor_reality': clifford_checks(), 'haar_pairing': tensor_checks(),
              'center_charge_closure': center_charge_checks(),
              'assertions': COUNT, 'primary_scientific_groups': 4,
              'physical_endpoint_calculations': 0, 'trajectory_construction': False,
              'accepted_completion_increment': '0'}
    encoded = json.dumps(result, indent=2, sort_keys=True)+'\n'
    path = HERE/'pointwise_reality_and_history_pairing_certificate.json'
    if args.write_certificate:
        path.write_text(encoded)
    else:
        require(path.read_text() == encoded)
    print(encoded)


if __name__ == '__main__':
    main()
