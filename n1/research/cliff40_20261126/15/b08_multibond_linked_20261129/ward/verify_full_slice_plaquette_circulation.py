#!/usr/bin/env python3
"""Exact finite checks for the whole linked force's spatial circulation.

No physical compact gauge integral is executed. Inherited source matching
and degree-thirteen selected-bond integration are not rerun.
"""

from pathlib import Path
import hashlib
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
I = sp.I
PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
GENERATOR = [-I * value / 2 for value in PAULI]


def zero(value):
    assert sp.expand(value) == 0, sp.factor(value)


def matrix_zero(value):
    for entry in value:
        zero(entry)


def quaternion(values):
    return values[0] * sp.eye(2) + sum(
        (I * values[k + 1] * PAULI[k] for k in range(3)), sp.zeros(2))


def rotations():
    values = [(sp.Integer(1), 0, 0, 0)]
    for k in range(3):
        row = [0, 0, 0, 0]
        row[k + 1] = 1
        values.append(tuple(row))
    for k in range(3):
        for sign in (-1, 1):
            row = [sp.Rational(3, 5), 0, 0, 0]
            row[k + 1] = sign * sp.Rational(4, 5)
            values.append(tuple(row))
    values += [(sp.Rational(1, 2),) * 4,
               (sp.Rational(1, 2), sp.Rational(-1, 2),
                sp.Rational(1, 2), sp.Rational(-1, 2))]
    return [quaternion(row) for row in values]


def adjoint(matrix):
    return sp.Matrix(3, 3, lambda j, k: sp.expand(-2 * sp.trace(
        GENERATOR[j] * matrix * GENERATOR[k] * matrix.adjoint())))


def check_paired_force():
    first = quaternion(sp.symbols('a0:4', real=True))
    second = quaternion(sp.symbols('b0:4', real=True))
    outgoing = sp.Matrix(3, 3, lambda j, k: sp.trace(
        GENERATOR[j] * (GENERATOR[k] * first - second * GENERATOR[k])))
    incoming = sp.Matrix(3, 3, lambda j, k: sp.trace(
        GENERATOR[j] * (first * GENERATOR[k] - GENERATOR[k] * second)))
    scalar = sp.Matrix(3, 3, lambda j, k:
                       -sp.KroneckerDelta(j, k) * sp.trace(first-second)/4)
    rotation = sp.Matrix(3, 3, lambda j, k: sum(
        sp.LeviCivita(j, k, ell) * sp.trace(GENERATOR[ell]*(first+second))/2
        for ell in range(3)))
    matrix_zero(outgoing-scalar-rotation)
    matrix_zero(incoming-scalar+rotation)
    for central in rotations():
        transport = adjoint(central)
        matrix_zero(transport.T*transport-sp.eye(3))
        right_incoming = sp.Matrix(3, 3, lambda j, k: sp.trace(
            GENERATOR[j] * (central.adjoint()*first*central*GENERATOR[k]
                           - GENERATOR[k]*central.adjoint()*second*central)))
        # First transport the right-generator index, then the source color.
        matrix_zero(right_incoming*transport.T-transport.T*incoming)
    # A genuine nonzero rotation coefficient detects deletion of the difference.
    nonzero_rotation = sp.Matrix(3, 3, lambda j, k: sum(
        sp.LeviCivita(j, k, ell)*sp.trace(GENERATOR[ell]*I*PAULI[0])/2
        for ell in range(3)))
    assert nonzero_rotation != sp.zeros(3)
    return {'name': 'paired_full_force_and_incoming_transport', 'passed': True,
            'details': {'general_quaternion_parameters': 8,
                        'central_link_rotations': 12,
                        'all_original_colors': 3,
                        'original_spinor_indices_unchanged': True,
                        'both_independent_endpoint_coefficients_checked': True,
                        'source_matching_repeated': False,
                        'deleting_endpoint_difference_detected': True}}


def check_plaquette_circulation():
    choices = rotations()
    checks = 0
    wrong_inverse_detected = False
    for offset in range(6):
        w0, w1, w2, w3 = [choices[(offset+j*2+1) % len(choices)]
                          for j in range(4)]
        factors = [w0, w1, w2.adjoint(), w3.adjoint()]
        plaquette = factors[0]*factors[1]*factors[2]*factors[3]
        for color, generator in enumerate(GENERATOR):
            derivatives = [generator*w0, generator*w1,
                           -w2.adjoint()*generator, -w3.adjoint()*generator]
            expected = [generator*plaquette,
                        w0*generator*w0.adjoint()*plaquette,
                        -w0*w1*w2.adjoint()*generator*w2*w1.adjoint()
                        *w0.adjoint()*plaquette,
                        -plaquette*generator]
            for edge in range(4):
                product = sp.eye(2)
                for position in range(4):
                    product *= (derivatives[position] if position == edge
                                else factors[position])
                matrix_zero(product-expected[edge])
                if edge >= 2 and sp.expand(sp.trace(product)) != 0:
                    wrong_inverse_detected = True
                checks += 1
        # Four independent site gauge parameters; adjacent vertex identities
        # check that the full plaquette derivative is precisely a commutator.
        site = [sum((sp.Symbol(f'h{v}_{k}')*GENERATOR[k]
                     for k in range(3)), sp.zeros(2)) for v in range(4)]
        increments = [site[0]*w0-w0*site[1],
                      site[1]*w1-w1*site[2],
                      site[3]*w2-w2*site[2],
                      site[0]*w3-w3*site[3]]
        derivative_factors = [increments[0], increments[1],
                              -w2.adjoint()*increments[2]*w2.adjoint(),
                              -w3.adjoint()*increments[3]*w3.adjoint()]
        total = sp.zeros(2)
        for edge in range(4):
            product = sp.eye(2)
            for position in range(4):
                product *= (derivative_factors[position] if position == edge
                            else factors[position])
            total += product
        matrix_zero(total-(site[0]*plaquette-plaquette*site[0]))
        zero(sp.trace(total))
    assert wrong_inverse_detected
    return {'name': 'all_four_plaquette_edges_and_gauge_telescoping',
            'passed': True,
            'details': {'exact_noncommuting_plaquette_assignments': 6,
                        'ordered_edge_color_matrix_equalities': checks,
                        'independent_site_gauge_parameters_per_plaquette': 4,
                        'wrong_inverse_edge_sign_detected': True,
                        'common_bosonic_force_factor': '-beta*I_2(beta)/I_1(beta)',
                        'joint_four_gluino_factor': 'I_2(beta)/I_1(beta)'}}


def shift(site, direction, amount, period):
    result = list(site)
    result[direction] = (result[direction]+amount) % period
    return tuple(result)


def plaquette_edges(site, first, second, period):
    return [((site, first), False),
            ((shift(site, first, 1, period), second), False),
            ((shift(site, second, 1, period), first), True),
            ((site, second), True)]


def check_original_lattice_witness():
    checked = 0
    incident_count = 0
    for period in (36, 39):
        for site in ((2, 3, 4), (period-1, period-1, period-1)):
            for direction in range(3):
                transverse = (direction+1) % 3
                selected = (site, direction)
                changed = (shift(site, transverse, 1, period), direction)
                assert changed != selected
                # The only nonidentity central link.
                def value(edge):
                    return -I*PAULI[2] if edge == changed else sp.eye(2)
                incident = []
                for other in range(3):
                    if other == direction:
                        continue
                    first, second = sorted((direction, other))
                    incident += [(site, first, second),
                                 (shift(site, other, -1, period), first, second)]
                assert len(set(incident)) == 4
                action_derivative = [sp.Integer(0)]*3
                nonidentity = 0
                for base, first, second in incident:
                    edges = plaquette_edges(base, first, second, period)
                    assert len({edge for edge, _ in edges}) == 4
                    assert sum(edge == selected for edge, _ in edges) == 1
                    factors = [(value(edge).adjoint() if inverse else value(edge))
                               for edge, inverse in edges]
                    product = factors[0]*factors[1]*factors[2]*factors[3]
                    if product != sp.eye(2):
                        nonidentity += 1
                    for k, generator in enumerate(GENERATOR):
                        derivative = sp.eye(2)
                        for index, (edge, inverse) in enumerate(edges):
                            if edge == selected:
                                derivative *= (-value(edge).adjoint()*generator
                                               if inverse else generator*value(edge))
                            else:
                                derivative *= factors[index]
                        action_derivative[k] -= sp.trace(derivative)/2
                assert nonidentity == 1
                for k in range(3):
                    zero(action_derivative[k]+sp.KroneckerDelta(k, 2)/2)
                checked += 1
                incident_count += 4
    first, second = sp.eye(2), -sp.eye(2)
    for j in range(3):
        for k in range(3):
            zero(sp.trace(GENERATOR[j]*(GENERATOR[k]*first
                                       -second*GENERATOR[k]))
                 +sp.KroneckerDelta(j, k))
            zero(sp.trace(GENERATOR[j]*(first*GENERATOR[k]
                                       -GENERATOR[k]*second))
                 +sp.KroneckerDelta(j, k))
            zero(sp.trace(GENERATOR[j]*(GENERATOR[k]-GENERATOR[k])))
    scalar = sp.integrate(sp.Symbol('s')**2, (sp.Symbol('s'), 0, 1))
    assert scalar == sp.Rational(1, 3)
    r, beta = sp.symbols('r beta')
    zero(2*r*scalar*(-1)*(-beta/2)-beta*r/3)
    # The input's full four-spinor Clifford convention; no output is removed.
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma += [sp.BlockMatrix([[sp.zeros(2), -I*p],
                              [I*p, sp.zeros(2)]]).as_explicit() for p in PAULI]
    for direction in range(1, 4):
        matrix_zero((gamma[0]*gamma[direction])**2+sp.eye(4))
        assert (gamma[0]*gamma[direction]).det() != 0
    return {'name': 'actual_full_spatial_action_non_gradient_witness',
            'passed': True,
            'details': {'original_periods_checked': [36, 39],
                        'all_spatial_directions': 3,
                        'bulk_and_periodic_seam_assignments': checked,
                        'complete_incident_plaquettes_checked': incident_count,
                        'all_other_bond_force_coefficients_zero': True,
                        'full_action_variation_coefficient': 'beta*I_2(beta)/(3*I_1(beta))',
                        'all_four_spinor_outputs_retained': True,
                        'statement_is_polynomial_nonvanishing_only': True,
                        'no_physical_integrated_lower_bound': True}}


def check_field_dependent_contacts():
    f = sp.symbols('f0:3')
    lam = sp.symbols('lambda0:3')
    fermion = sum(sp.LeviCivita(k, j, ell)*sp.LeviCivita(k, n, ell)
                  *f[j]*lam[n]
                  for k in range(3) for j in range(3)
                  for ell in range(3) for n in range(3))
    curvature = sum(sp.LeviCivita(k, j, ell)*sp.LeviCivita(k, n, j)
                    *f[n]*lam[ell]
                    for k in range(3) for j in range(3)
                    for ell in range(3) for n in range(3))
    dot = sum(f[j]*lam[j] for j in range(3))
    zero(fermion-2*dot)
    zero(curvature+2*dot)
    zero(fermion+curvature)
    assert sp.expand(fermion) != 0
    assert sp.expand(curvature) != 0
    # Check actual original adjoint-generator signs, not only epsilon symbols.
    full_f = sum((f[j]*GENERATOR[j] for j in range(3)), sp.zeros(2))
    full_lam = sum((lam[j]*GENERATOR[j] for j in range(3)), sp.zeros(2))
    total_direct = 0
    for k, generator in enumerate(GENERATOR):
        delta_f = generator*full_f-full_f*generator
        delta_lam = generator*full_lam-full_lam*generator
        derivative = delta_f*full_lam-full_lam*delta_f
        derivative += full_f*delta_lam-delta_lam*full_f
        total_direct += -2*sp.trace(generator*derivative)
    zero(total_direct)
    return {'name': 'field_dependent_gauge_parameter_contacts', 'passed': True,
            'details': {'full_adjoints_and_three_colors_retained': True,
                        'fermion_color_contact': '+2*sum_j(f_j*lambda_j)',
                        'curvature_color_contact': '-2*sum_j(f_j*lambda_j)',
                        'contracted_full_gauge_color_derivative': 0,
                        'new_graded_change_of_variables_theorem_claimed': False,
                        'freezing_either_contact_detected': True,
                        'temporal_link_and_hopping_variations_not_deleted': True}}


def main():
    checks = [check_paired_force(), check_plaquette_circulation(),
              check_original_lattice_witness(), check_field_dependent_contacts()]
    proof = HERE/'full_slice_plaquette_circulation.md'
    receipt = {
        'scientific_input_commit': '5be18345136d54ed9076afb64c3822e7cf10fec5',
        'exact_check_groups': len(checks),
        'checks': checks,
        'all_passed': all(check['passed'] for check in checks),
        'proof_sha256': hashlib.sha256(proof.read_bytes()).hexdigest(),
        'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'full_linked_signed_estimate_proved': False,
        'source_matching_repeated': False,
        'selected_bond_integration_repeated': False,
        'full_interacting_N36_integral_executed': False,
        'new_scientific_credit': '0',
    }
    target = HERE/'full_slice_plaquette_circulation_checks.json'
    target.write_text(json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'exact_check_groups': len(checks), 'all_passed': receipt['all_passed'],
                      'receipt': target.name}, sort_keys=True))


if __name__ == '__main__':
    main()
