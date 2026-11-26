#!/usr/bin/env python3
"""Exact checks of the complete Wilson defect adjoint and source interface.

The local cubic check keeps all 108 Majorana coordinates on the nine-site
support, all four output spinors, all directions, and all adjoint colors.
The separate two-mode coherent fixture uses its entire four-state space.
Neither fixture substitutes for the fixed-boundary analytic Ward proof.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
COUNTS: dict[str, int] = {}


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] = COUNTS.get(label, 0) + 1


def exact_zero(label, expression):
    check(label, sp.cancel(sp.expand(expression)) == 0)


def matrix_equal(label, left, right):
    check(label+'_shape', left.shape == right.shape)
    for a, b in zip(left, right):
        exact_zero(label+'_entries', a-b)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_word(word):
    if len(set(word)) != len(word):
        return 0, ()
    inversions = sum(word[i] > word[j] for i in range(len(word))
                     for j in range(i+1, len(word)))
    return (-1 if inversions % 2 else 1), tuple(sorted(word))


def add_term(polynomial, word, coefficient):
    sign, ordered = canonical_word(word)
    if not sign or coefficient == 0:
        return
    polynomial[ordered] = sp.expand(polynomial.get(ordered, 0)+sign*coefficient)
    if polynomial[ordered] == 0:
        del polynomial[ordered]


def polynomial_equal(label, left, right):
    for word in sorted(set(left) | set(right)):
        exact_zero(label, left.get(word, 0)-right.get(word, 0))


def run():
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    gamma0 = sp.diag(1, 1, -1, -1)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [gamma0]+[zero2.row_join(sp.I*p).col_join(
        (-sp.I*p).row_join(zero2)) for p in sigma]
    coherent_reflection = -charge*gamma0
    matrix_equal('fermion_action_reflection',
                 coherent_reflection.T*charge.conjugate()*coherent_reflection, -charge)
    matrix_equal('full_current_readout_one_sign',
                 -charge.T*coherent_reflection, gamma0)
    matrix_equal('full_current_readout_two_sign',
                 -(charge*gamma0).T*coherent_reflection, sp.eye(4))
    for mu in range(4):
        matrix_equal('four_direction_dirac_reflection',
                     (-1 if mu == 0 else 1)*gamma[mu].conjugate()*coherent_reflection,
                     coherent_reflection*gamma[mu])
        for nu in range(mu+1, 4):
            matrix_equal('six_plane_clover_reflection',
                         (-1 if mu == 0 else 1)*(gamma[mu]*gamma[nu]).conjugate()
                         *coherent_reflection,
                         coherent_reflection*gamma[mu]*gamma[nu])

    # Exact noncommuting adjoint links, in the original real color frame.
    outgoing_base = sp.Matrix([[1, 0, 0],
                              [0, sp.Rational(-7, 25), sp.Rational(-24, 25)],
                              [0, sp.Rational(24, 25), sp.Rational(-7, 25)]])
    incoming_base = sp.Matrix([[sp.Rational(-119, 169), 0, sp.Rational(120, 169)],
                              [0, 1, 0],
                              [sp.Rational(-120, 169), 0, sp.Rational(-119, 169)]])
    color_cycle = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    generators = [sp.Matrix(3, 3, lambda c, b: sp.LeviCivita(a, b, c))
                  for a in range(3)]
    for link in [outgoing_base, incoming_base]:
        matrix_equal('exact_adjoint_link_orthogonality', link.T*link, sp.eye(3))
        exact_zero('exact_adjoint_link_determinant', link.det()-1)
    check('noncommuting_original_link_fixture',
          outgoing_base*incoming_base != incoming_base*outgoing_base)
    for a in range(3):
        transported = sum((incoming_base.T[a, b]*generators[b]*incoming_base
                           for b in range(3)), sp.zeros(3))
        matrix_equal('original_incoming_force_is_right_derivative',
                     transported, incoming_base*generators[a])

    local_charge = sp.kronecker_product(sp.eye(3), charge, sp.eye(3))

    def force_majorana_matrix(mu, color, outgoing, incoming):
        # Local site order is minus, center, plus, with all 4x3 entries.
        derivative = sp.zeros(36)
        forward = (sp.eye(4)-gamma[mu])/2
        backward = (sp.eye(4)+gamma[mu])/2
        derivative[12:24, 24:36] = -sp.kronecker_product(
            forward, generators[color]*outgoing)
        derivative[24:36, 12:24] = sp.kronecker_product(
            backward, outgoing.T*generators[color])
        derivative[0:12, 12:24] = -sp.kronecker_product(
            forward, incoming*generators[color])
        derivative[12:24, 0:12] = sp.kronecker_product(
            backward, generators[color]*incoming.T)
        return local_charge*derivative

    force_original, force_reflected = {}, {}
    for mu in range(4):
        rotation = color_cycle**mu
        outgoing = rotation*outgoing_base*rotation.T
        incoming = rotation*incoming_base*rotation.T
        site_reflection = sp.Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]])
        if mu != 0:
            site_reflection = sp.eye(3)
        field_reflection = sp.kronecker_product(site_reflection,
                                               coherent_reflection, sp.eye(3))
        for color in range(3):
            original = force_majorana_matrix(mu, color, outgoing, incoming)
            reflected = (force_majorana_matrix(mu, color, incoming.T, outgoing.T)
                         if mu == 0 else original)
            force_original[mu, color] = original
            force_reflected[mu, color] = reflected
            matrix_equal('complete_original_force_skew_matrix', original.T, -original)
            matrix_equal('complete_point_split_force_reflection',
                         -field_reflection.T*reflected.conjugate()*field_reflection,
                         (-1 if mu == 0 else 1)*original)

    # Assemble the actual coefficient of g^2 in the full cubic B0 source.
    # Nine sites: center0 and plus/minus neighbors1,...,8. Every site has
    # twelve original Majorana coordinates, hence exactly108 variables.
    def global_index(mu, local_index):
        local_site, remainder = divmod(local_index, 12)
        site = [2+2*mu, 0, 1+2*mu][local_site]
        return 12*site+remainder

    def full_cubic(matrices):
        result = [dict() for _ in range(4)]
        for mu in range(4):
            for color in range(3):
                matrix = matrices[mu, color]
                nonzero_bilinear = [(i, j, 2*matrix[i, j])
                                    for i in range(36) for j in range(i+1, 36)
                                    if matrix[i, j] != 0]
                for output_spin in range(4):
                    for input_spin in range(4):
                        clifford = gamma[mu][output_spin, input_spin]
                        if clifford == 0:
                            continue
                        center_index = 3*input_spin+color
                        for i, j, coefficient in nonzero_bilinear:
                            add_term(result[output_spin],
                                     (center_index, global_index(mu, i), global_index(mu, j)),
                                     sp.Rational(1, 4)*clifford*coefficient)
        return result

    original_cubic = full_cubic(force_original)
    reflected_link_cubic = full_cubic(force_reflected)
    reflection_entries = {}
    for spin in range(4):
        nonzero = [(j, coherent_reflection[spin, j]) for j in range(4)
                   if coherent_reflection[spin, j] != 0]
        check('coherent_reflection_is_signed_permutation', len(nonzero) == 1)
        reflection_entries[spin] = nonzero[0]

    def reflect_variable(index):
        site, spin_color = divmod(index, 12)
        spin, color = divmod(spin_color, 3)
        if site == 1:
            site = 2
        elif site == 2:
            site = 1
        reflected_spin, coefficient = reflection_entries[spin]
        return 12*site+3*reflected_spin+color, coefficient

    theta_cubic = [dict() for _ in range(4)]
    for output_spin in range(4):
        for word, coefficient in reflected_link_cubic[output_spin].items():
            new_word = []
            new_coefficient = sp.conjugate(coefficient)
            for index in reversed(word):
                reflected_index, sign = reflect_variable(index)
                new_word.append(reflected_index)
                new_coefficient *= sign
            add_term(theta_cubic[output_spin], tuple(new_word), new_coefficient)
        reflected_output, sign = reflection_entries[output_spin]
        expected = {word: sign*coefficient
                    for word, coefficient in original_cubic[reflected_output].items()}
        polynomial_equal('entire_original_cubic_polynomial_reflection',
                         theta_cubic[output_spin], expected)
    all_sites = {index//12 for polynomial in original_cubic for word in polynomial
                 for index in word}
    all_colors = {index % 3 for polynomial in original_cubic for word in polynomial
                  for index in word}
    all_spins = {(index % 12)//3 for polynomial in original_cubic for word in polynomial
                 for index in word}
    check('all_nine_original_cubic_support_sites', all_sites == set(range(9)))
    check('all_three_original_adjoint_colors', all_colors == {0, 1, 2})
    check('all_four_original_spinor_positions', all_spins == {0, 1, 2, 3})
    check('nonzero_point_split_cubic_term_retained',
          all(len(polynomial) > 0 for polynomial in original_cubic))

    # Complete two-mode coherent fixture, including nonzero pairing.
    annihilation = []
    for mode in range(2):
        matrix = sp.zeros(4)
        for state in range(4):
            if (state >> mode) & 1:
                sign = -1 if (state & ((1 << mode)-1)).bit_count() % 2 else 1
                matrix[state ^ (1 << mode), state] = sign
        annihilation.append(matrix)
    creation = [matrix.T for matrix in annihilation]
    q = sp.Rational(1, 4)
    spatial = sp.Matrix([[1, sp.Rational(1, 4)], [sp.Rational(1, 4), sp.Rational(3, 2)]])
    pairing = sp.Matrix([[0, sp.I/5], [-sp.I/5, 0]])
    one_particle = q*spatial.inv()
    second_quantized = sp.zeros(4)
    second_quantized[0, 0] = 1
    second_quantized[1:3, 1:3] = one_particle
    second_quantized[3, 3] = one_particle.det()
    left_pairing = sp.eye(4)-sum((pairing[i, j]*annihilation[i]*annihilation[j]
                                 for i in range(2) for j in range(2)), sp.zeros(4))/(2*q)
    full_density = left_pairing*spatial.det()*second_quantized*left_pairing.conjugate().T
    matrix_equal('complete_coherent_density_hermitian', full_density,
                 full_density.conjugate().T)
    for size in range(1, 5):
        check('complete_coherent_density_positive', full_density[:size, :size].det() > 0)

    def source_map(word):
        sign, ordered = canonical_word(word)
        if not sign:
            return sp.zeros(4)
        left, right = sp.eye(4), sp.eye(4)
        for index in ordered:
            if index < 2:
                left = left*annihilation[index]
            else:
                right = right*creation[index-2]
        return sign*2**len(word)*left*full_density*right

    def theta_coherent_word(word):
        return tuple(index+2 if index < 2 else index-2 for index in reversed(word))

    coherent_monomials = 0
    coherent_cubic_monomials = 0
    for degree in range(5):
        for word in itertools.combinations(range(4), degree):
            matrix_equal('complete_joint_coherent_source_adjoint',
                         source_map(theta_coherent_word(word)),
                         source_map(word).conjugate().T)
            coherent_monomials += 1
            coherent_cubic_monomials += degree == 3
    joint_cubic = source_map((0, 2, 1))
    naive_cubic = source_map((0,))*full_density.inv()*source_map((2,))
    naive_cubic = naive_cubic*full_density.inv()*source_map((1,))
    contact = joint_cubic-naive_cubic
    check('complete_cubic_source_contact_nonzero', contact != sp.zeros(4))

    # Exact transfer-word adjoint: B0^(4)=-[T^2,S0^(2)]/2-m T chi^(2) T.
    mass = sp.symbols('m', real=True)
    operator_polynomial = []
    for spin in range(4):
        operator_polynomial.append({('T', 'T', f'S{spin}'): -sp.Rational(1, 2),
                                    (f'S{spin}', 'T', 'T'): sp.Rational(1, 2),
                                    ('T', f'chi{spin}', 'T'): -mass})
    for spin in range(4):
        adjoint = {}
        for word, coefficient in operator_polynomial[spin].items():
            reflected_word = []
            reflected_coefficient = sp.conjugate(coefficient)
            for atom in reversed(word):
                if atom == 'T':
                    reflected_word.append(atom)
                elif atom.startswith('chi'):
                    index, sign = reflection_entries[int(atom[3:])]
                    reflected_word.append(f'chi{index}')
                    reflected_coefficient *= sign
                else:
                    index, sign = reflection_entries[int(atom[1:])]
                    reflected_word.append(f'S{index}')
                    reflected_coefficient *= -sign
            adjoint[tuple(reflected_word)] = reflected_coefficient
        index, sign = reflection_entries[spin]
        expected = {word: sign*coefficient for word, coefficient
                    in operator_polynomial[index].items()}
        polynomial_equal('full_fixed_boundary_ward_word_adjoint', adjoint, expected)
    left_eigenvalue, right_eigenvalue = sp.symbols('lambda_r lambda_s', positive=True)
    source_value, current_value = sp.symbols('S0 chi', commutative=True)
    exact_zero('fixed_boundary_centered_difference_eigenfactor',
               -(left_eigenvalue**2*source_value-source_value*right_eigenvalue**2)/2
               -mass*left_eigenvalue*current_value*right_eigenvalue
               +(left_eigenvalue**2-right_eigenvalue**2)*source_value/2
               +mass*left_eigenvalue*right_eigenvalue*current_value)

    # General complex mixed amplitude: both terms survive before cancellation.
    c2, divergence_norm, real_s2, imag_s2 = sp.symbols(
        'c2 divergence_norm real_s2 imag_s2', real=True)
    s2 = real_s2+sp.I*imag_s2
    defect_norm = divergence_norm+mass*(s2+sp.conjugate(s2))+mass**2*c2
    b2 = -s2-mass*c2
    exact_zero('full_physical_mass_cancellation',
               c2*defect_norm-b2*sp.conjugate(b2)
               -c2*divergence_norm+s2*sp.conjugate(s2))

    sources = json.loads((ROOT/'source_registry.json').read_text())
    for source in sources:
        data = (ROOT/source['file']).read_bytes()
        check('immutable_source_bytes', len(data) == source['bytes'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == source['sha256'])
        check('immutable_source_git_blob', hashlib.sha1(
            b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == source['git_blob'])

    cubic_serialized = [{','.join(map(str, word)): str(coefficient)
                        for word, coefficient in sorted(polynomial.items())}
                       for polynomial in original_cubic]
    cubic_hash = hashlib.sha256(json.dumps(cubic_serialized, sort_keys=True).encode()).hexdigest()
    return {
        'status': 'PASS',
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/b08_determinant_signal; human operator Li Botao',
        'scope': 'Exact full-spinor/color local Wilson cubic reflection, complete coherent-source adjoints and contacts, fixed-boundary transfer-word algebra and mass cancellation. The analytic open-strip Ward proof is separate; no fixture establishes a uniform B08 estimate. Wilson40 unchanged.',
        'arithmetic': 'Exact integer, rational and Gaussian-rational SymPy operations; no floating-point decisions',
        'sympy_version': sp.__version__,
        'proof_sha256': sha256(ROOT/'full_ward_defect_adjoint.md'),
        'verifier_sha256': sha256(Path(__file__)),
        'source_registry_sha256': sha256(ROOT/'source_registry.json'),
        'counts': COUNTS,
        'original_cubic_support_sites': 9,
        'original_majorana_coordinates_on_support': 108,
        'original_output_spinor_positions': 4,
        'original_adjoint_colors': 3,
        'original_hopping_directions': 4,
        'nonzero_cubic_monomials_by_output_spinor': [len(poly) for poly in original_cubic],
        'full_cubic_coefficient_sha256': cubic_hash,
        'complete_coherent_complex_modes': 2,
        'complete_coherent_fock_states': 4,
        'all_coherent_source_monomials': coherent_monomials,
        'all_coherent_cubic_monomials': coherent_cubic_monomials,
        'full_coherent_cubic_contact': [[str(value) for value in contact.row(row)]
                                       for row in range(4)],
        'sources': sources,
    }


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write', action='store_true')
    group.add_argument('--check', action='store_true')
    args = parser.parse_args()
    certificate = run()
    path = ROOT/'full_ward_defect_adjoint_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate, indent=2, sort_keys=True)+'\n')
    else:
        check('certificate_exact_replay', json.loads(path.read_text()) == certificate)
    print(json.dumps({'status': 'PASS', 'checks': sum(COUNTS.values()),
                      'full_original_cubic_coordinates': 108,
                      'cubic_monomials_by_output_spinor': certificate[
                          'nonzero_cubic_monomials_by_output_spinor'],
                      'complete_coherent_monomials': certificate['all_coherent_source_monomials']},
                     sort_keys=True))


if __name__ == '__main__':
    main()
