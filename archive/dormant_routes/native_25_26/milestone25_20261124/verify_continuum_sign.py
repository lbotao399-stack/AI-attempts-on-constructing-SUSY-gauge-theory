#!/usr/bin/env python3
"""Full-spin/color check of the left-odd-parameter SUSY convention.

Uses the project's four Euclidean gamma matrices and all twelve adjoint Majorana
Grassmann coordinates. No field sector is used as a replacement for the theory.
"""

from itertools import combinations, permutations, product
import json

import sympy as s
from sympy.physics.matrices import msigma


gamma = [s.kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3)]
gamma.append(s.kronecker_product(msigma(1), s.eye(2)))
charge = gamma[1] * gamma[3]
zero = s.zeros(4)
assert charge.T == -charge
for mu, nu in product(range(4), repeat=2):
    assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == 2 * (mu == nu) * s.eye(4)
for mu in range(4):
    assert (charge * gamma[mu]).T == charge * gamma[mu]
for mu, nu in combinations(range(4), 2):
    two_form = gamma[mu] * gamma[nu]
    assert two_form.T * charge == -charge * two_form

spin = [charge * matrix for matrix in gamma]
for a, b, c, d in product(range(4), repeat=4):
    assert s.simplify(sum(matrix[a, b] * matrix[c, d] + matrix[a, c] * matrix[b, d] + matrix[a, d] * matrix[b, c] for matrix in spin)) == 0

# Independent second derivatives of a gauge potential give all local closed
# curvature first jets. The tests keep every spinor matrix entry.
mixed_checks = 0
wrong_sign_witness = None
for potential_axis in range(4):
    for first in range(4):
        for second in range(first, 4):
            def potential_jet(axis, derivative1, derivative2):
                return s.Integer(axis == potential_axis and tuple(sorted((derivative1, derivative2))) == (first, second))

            def curvature_jet(mu, nu, derivative):
                return potential_jet(nu, derivative, mu) - potential_jet(mu, derivative, nu)

            divergence = [sum(curvature_jet(mu, nu, mu) for mu in range(4)) for nu in range(4)]
            product_derivative = sum((curvature_jet(mu, nu, rho) * gamma[mu] * gamma[nu] * gamma[rho] for mu, nu in combinations(range(4), 2) for rho in range(4)), zero)
            vector_part = -sum((divergence[nu] * gamma[nu] for nu in range(4)), zero)
            assert product_derivative == vector_part

            # Common factor g^{-1} and the ordered lambda^T (...) xi omitted.
            gauge_variation = -sum((divergence[nu] * charge * gamma[nu] for nu in range(4)), zero)
            fermion_variation = -(charge * product_derivative).T
            assert gauge_variation + fermion_variation == zero
            mixed_checks += 1
            wrong = -gauge_variation + fermion_variation
            if wrong != zero and wrong_sign_witness is None:
                wrong_sign_witness = {
                    'potential_axis': potential_axis,
                    'second_derivative_axes': [first, second],
                    'nonzero_residual_matrix': [[str(x) for x in wrong.row(i)] for i in range(4)]
                }

# Cubic variation from the gauge field inside the gluino kinetic operator.
# The color structure is epsilon_{jki}; each word keeps one generator from
# each adjoint color. We nevertheless check all C(12,3) coefficients for each
# of the four independent commuting spinor-parameter coordinates.
fierz_checks = 0
for parameter_spin in range(4):
    coefficients = {word: s.Integer(0) for word in combinations(range(12), 3)}
    for color_i, color_j, color_k in permutations(range(3)):
        color_sign = s.LeviCivita(color_j, color_k, color_i)
        for mu in range(4):
            for spin_i, spin_k, spin_j in product(range(4), repeat=3):
                coefficient = -s.Rational(1, 2) * color_sign * spin[mu][spin_i, spin_k] * spin[mu][spin_j, parameter_spin]
                if coefficient == 0:
                    continue
                word = (4 * color_i + spin_i, 4 * color_j + spin_j, 4 * color_k + spin_k)
                sign = (-1) ** sum(word[i] > word[j] for i in range(3) for j in range(i + 1, 3))
                coefficients[tuple(sorted(word))] += sign * coefficient
    for coefficient in coefficients.values():
        assert s.simplify(coefficient) == 0
        fierz_checks += 1

assert wrong_sign_witness is not None
print(json.dumps({
    'result': 'pass',
    'correct_left_odd_parameter_variation': {'gauge': '+g lambda^T C gamma_mu xi', 'gluino': '-g^(-1) gamma(F) xi'},
    'mixed_action_jet_checks': mixed_checks,
    'four_spinor_Fierz_tensor_entries_checked': 256,
    'full_twelve_component_cubic_coefficients_checked': fierz_checks,
    'wrong_relative_sign_rejected_by': wrong_sign_witness,
    'scope': 'Exact Clifford, Grassmann and color identities in the continuum normalization check; no lattice algebra or continuum-limit claim.'
}, indent=2))
