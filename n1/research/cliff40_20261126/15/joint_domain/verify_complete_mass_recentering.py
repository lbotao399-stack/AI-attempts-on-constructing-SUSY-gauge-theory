#!/usr/bin/env python3
"""Exact controls for the complete bare-block mass-recentering theorem.

The matrix fixture is auxiliary, with all four spin and three color
coordinates retained. It checks identities and normalization; the written
proof, using the actual N15 Poincare inequality, supplies the all-compact
and all-volume statement. No floating-point arithmetic is used.
"""
from __future__ import annotations

import json
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent


def zero(matrix):
    return all(s.cancel(entry) == 0 for entry in matrix)


def pfaffian(matrix):
    """Exact skew elimination, retaining the full input matrix."""
    assert matrix.rows == matrix.cols and matrix.rows % 2 == 0
    assert zero(matrix + matrix.T)
    work = s.MutableDenseMatrix(matrix)
    result = s.Integer(1)
    for first in range(0, work.rows, 2):
        candidates = [j for j in range(first + 1, work.rows)
                      if work[first, j] != 0]
        if not candidates:
            return s.Integer(0)
        pivot_index = candidates[0]
        if pivot_index != first + 1:
            work.row_swap(first + 1, pivot_index)
            work.col_swap(first + 1, pivot_index)
            result = -result
        pivot = work[first, first + 1]
        result *= pivot
        for j in range(first + 2, work.rows):
            for k in range(j + 1, work.rows):
                work[j, k] = s.cancel(work[j, k]
                    + (work[first + 1, j] * work[first, k]
                       - work[first, j] * work[first + 1, k]) / pivot)
                work[k, j] = -work[j, k]
    return s.cancel(result)


def symbolic_density_and_contacts():
    m = s.Symbol('m', real=True)
    coarse_volume = s.Symbol('V_c', integer=True, positive=True)
    coarse_quad, mixed, fine_kinetic, fine_quad, fine_average = s.symbols(
        'coarse_quad mixed fine_kinetic fine_quad fine_average')
    original = (-3*coarse_quad/2 + s.sqrt(3)*mixed
                - (fine_kinetic + m*fine_quad + fine_average)/2)
    auxiliary_kernel = (-3*coarse_quad/(2*(1+m)) + s.sqrt(3)*mixed
                        - (1+m)*fine_average/2)
    coarse_mass = -3*m*coarse_quad/(2*(1+m))
    recentered_fine = -(fine_kinetic + m*(fine_quad-fine_average))/2
    assert s.cancel(original - auxiliary_kernel - coarse_mass
                    - recentered_fine) == 0
    kernel_score = (6*coarse_volume/(1+m)
                    + s.diff(auxiliary_kernel, m))
    complete_score = (-6*coarse_volume/(1+m) + kernel_score
                      + s.diff(coarse_mass + recentered_fine, m))
    assert s.cancel(complete_score + fine_quad/2) == 0
    for order in range(1, 5):
        assert s.cancel(s.diff(original - auxiliary_kernel - coarse_mass
                               - recentered_fine, m, order)) == 0
    assert s.cancel(kernel_score - 6*coarse_volume/(1+m)
                    - 3*coarse_quad/(2*(1+m)**2) + fine_average/2) == 0
    # A missing normalizer or compensating kernel term is genuinely detected.
    assert s.cancel(complete_score + 6*coarse_volume/(1+m)
                    + fine_quad/2) != 0
    assert s.cancel(original - auxiliary_kernel - coarse_mass
                    + (fine_kinetic + m*fine_quad)/2) != 0
    return {
        'quadratic_identity': True,
        'logarithmic_mass_contact': '-fine_quad/2',
        'mass_derivative_orders_checked': [1, 2, 3, 4],
        'missing_scalar_derivative_rejected': True,
        'missing_fine_compensation_rejected': True,
    }


def rational_prices():
    assert s.Rational(217,216)**2 - s.Rational(109,108) == s.Rational(1,46656)
    difference = s.Rational(49,16) - s.Rational(653**2,3*216**2)
    assert difference == s.Rational(2243,139968) and difference > 0
    m = s.Symbol('m', real=True)
    mapped_mass = 3*m/(1+m)
    assert mapped_mass.subs(m,-s.Rational(1,108)) == -s.Rational(3,107)
    assert mapped_mass.subs(m,s.Rational(1,108)) == s.Rational(3,109)
    assert s.cancel(s.diff(mapped_mass,m)-3/(1+m)**2) == 0
    assert 1 + 54*(-s.Rational(1,108)) == s.Rational(1,2)
    assert 2 - s.Rational(7,4) == s.Rational(1,4)
    assert 24*s.Rational(3,107) == s.Rational(72,107)
    return {
        'mass_interval': ['-1/108', '1/108'],
        'fine_gap': '1/108',
        'negative_mass_Wilson_remainder': '1/2',
        'row_price_upper_bound': '653/(216*sqrt(3)) < 7/4',
        'squared_price_margin': str(difference),
        'complete_fermionic_differential_price': 4,
        'coarse_mass_endpoints': ['-3/107', '3/109'],
        'local_mass_quadratic_price': '72/107',
    }


def complete_fixture():
    # Full spin/color tensor structure: three auxiliary fine sites,
    # two auxiliary coarse sites. This is not an admitted physical lattice.
    sigma1 = s.Matrix([[0,1],[1,0]])
    epsilon = s.Matrix([[0,1],[-1,0]])
    charge = s.kronecker_product(sigma1,epsilon)
    gamma0 = s.diag(1,1,-1,-1)
    assert charge.T == -charge and charge*charge == -s.eye(4)
    assert charge*gamma0*charge.inv() == -gamma0.T
    average = s.Matrix([[s.Rational(1,2),s.Rational(1,3),0],
                        [0,s.Rational(1,4),s.Rational(1,3)]])
    complement = s.eye(3)-average.T*average
    complement_minors = [s.cancel(complement[:k,:k].det()) for k in range(1,4)]
    assert all(value > 0 for value in complement_minors)
    extra = s.diag(s.Rational(1,25),s.Rational(1,30),s.Rational(1,35))
    wilson_site = complement/54 + extra
    derivative = s.Matrix([[0,s.Rational(1,7),-s.Rational(1,11)],
                           [-s.Rational(1,7),0,s.Rational(1,13)],
                           [s.Rational(1,11),-s.Rational(1,13),0]])
    Q = s.kronecker_product(s.eye(4),s.eye(3),average)
    W = s.kronecker_product(s.eye(4),s.eye(3),wilson_site)
    G = s.kronecker_product(gamma0,s.eye(3),derivative)
    C_f = s.kronecker_product(charge,s.eye(3),s.eye(3))
    C_c = s.kronecker_product(charge,s.eye(3),s.eye(2))
    fine = s.eye(36)
    coarse = s.eye(24)
    F = fine  # every fine source row, without deleting a source generator
    assert not zero(Q*Q.T-coarse)
    assert zero(C_c*Q-Q*C_f)
    assert zero(fine-Q.T*Q-54*W+54*s.kronecker_product(s.eye(4),s.eye(3),extra))
    assert not zero(W*G-G*W)
    assert G.conjugate().T == -G
    reports = []
    for m in (-s.Rational(1,108),s.Integer(0),s.Rational(1,108)):
        D = m*fine+W+G
        lifted = D+Q.T*Q
        assert zero((C_f*lifted).T+C_f*lifted)
        inverse = lifted.inv()
        output = 3*coarse-3*Q*inverse*Q.T
        test_lift = inverse*Q.T
        mean_residual = Q*test_lift-coarse/(1+m)
        positive_part = W+m*(fine-Q.T*Q)
        # Strict positivity in this fixture follows from the 3x3 exact minors.
        site_positive = wilson_site+m*complement
        positive_minors = [s.cancel(site_positive[:k,:k].det()) for k in range(1,4)]
        assert all(value > 0 for value in positive_minors)
        square_rhs = ((1+m)*mean_residual.conjugate().T*mean_residual
                      +test_lift.conjugate().T*positive_part*test_lift)
        square_lhs = (output+output.conjugate().T)/6 - m*coarse/(1+m)
        assert zero(square_lhs-square_rhs)
        assert not zero(output-output.conjugate().T)
        assert not zero(lifted*lifted.conjugate().T-lifted.conjugate().T*lifted)

        recentered_fine = D-m*Q.T*Q
        auxiliary_lifted = recentered_fine+(1+m)*Q.T*Q
        assert auxiliary_lifted == lifted
        auxiliary_output = 3*coarse/(1+m)-3*Q*inverse*Q.T
        assert zero(auxiliary_output-output+3*m*coarse/(1+m))
        # The fine/retained/source exponent is compared as a complete skew
        # matrix. Equality of the matrix and scalar implies equality of
        # every coefficient in the full terminating Grassmann exponential.
        coupling = (-s.sqrt(3)*Q.T*C_c).row_join(F.T)
        retained = s.diag(3*C_c,s.zeros(36))
        schur = retained+coupling.T*(C_f*lifted).inv()*coupling
        linear_source = s.sqrt(3)*F*inverse*Q.T
        contact = F*inverse*C_f.inv()*F.T
        predicted = (C_c*output).row_join(linear_source.T).col_join(
            (-linear_source).row_join(contact))
        assert schur.shape == (60,60) and zero(schur-predicted)
        assert zero(schur+schur.T)
        auxiliary_retained = s.diag(3*C_c/(1+m),s.zeros(36))
        auxiliary_schur = auxiliary_retained+coupling.T*(C_f*auxiliary_lifted).inv()*coupling
        extracted_mass = s.diag(3*m*C_c/(1+m),s.zeros(36))
        assert zero(schur-auxiliary_schur-extracted_mass)
        # The original eta rows, mixed source map and eta-eta contact agree.
        assert auxiliary_schur[:24,24:] == schur[:24,24:]
        assert auxiliary_schur[24:,24:] == schur[24:,24:]
        scalar_original = s.Integer(3)**(-12)
        scalar_recentered = (1+m)**(-12)*(3/(1+m))**(-12)
        assert s.cancel(scalar_original-scalar_recentered) == 0
        pf_ratio = s.cancel(pfaffian(C_f*lifted)/pfaffian(C_f))
        one_spin_determinant = s.cancel((m*s.eye(3)+wilson_site+derivative+average.T*average).det())
        assert one_spin_determinant > 0
        assert pf_ratio == one_spin_determinant**6
        assert s.cancel(pf_ratio**2-lifted.det()) == 0

        if m != 0:
            wrong_lifted = D+(1+m)*Q.T*Q
            assert not zero(wrong_lifted-lifted)
            wrong_source = s.sqrt(3)*F*wrong_lifted.inv()*Q.T
            assert not zero(wrong_source-linear_source)
            wrong_precision_schur = retained+coupling.T*(C_f*auxiliary_lifted).inv()*coupling
            assert not zero(schur-wrong_precision_schur-extracted_mass)
        reports.append({
            'mass': str(m),
            'recentered_site_positive_minors': [str(value) for value in positive_minors],
            'one_spin_determinant': str(one_spin_determinant),
            'normalized_full_pfaffian': 'one_spin_determinant**6 > 0',
            'complete_square_identity': True,
            'fine_non_normal': True,
            'coarse_non_Hermitian': True,
            'full_bordered_source_matrix_equal': True,
            'all_original_source_rows_and_contacts_equal': True,
        })
    return {
        'scope': 'auxiliary exact matrix fixture, not an admitted physical lattice',
        'full_spin': 4,
        'full_color': 3,
        'fine_dimension': 36,
        'coarse_dimension': 24,
        'original_source_generators': 36,
        'retained_plus_source_generators': 60,
        'complete_quadratic_matrix_entries': 3600,
        'Q_not_coisometric': True,
        'I_minus_QdaggerQ_positive_minors': [str(value) for value in complement_minors],
        'masses': reports,
        'omitted_compensation_changes_physical_source_map': True,
        'unchanged_precision_negative_control_rejected': True,
    }


def normalized_law_and_marks():
    m,u,v = s.symbols('m u v',real=True)
    Q0 = s.Matrix([[s.Rational(1,2),s.Rational(1,3),0],
                   [0,s.Rational(1,4),s.Rational(1,3)]])
    Qu = s.Matrix([[0,1,0],[1,0,-1]])
    Qv = s.Matrix([[1,0,1],[0,-1,0]])
    Quv = s.Matrix([[0,0,1],[1,0,0]])
    varied = Q0+u*Qu+v*Qv+u*v*Quv
    fine_compensation = -m*varied.T*varied
    kernel_compensation = m*varied.T*varied
    for first,second in ((1,0),(0,1),(1,1),(2,0),(0,2)):
        assert zero(s.diff(fine_compensation+kernel_compensation,u,first,v,second))
    exact_mixed = s.diff(varied.T*varied,u,v).subs({u:0,v:0})
    complete_mixed = Quv.T*Q0+Qu.T*Qv+Qv.T*Qu+Q0.T*Quv
    assert exact_mixed == complete_mixed
    assert not zero(exact_mixed-Quv.T*Q0-Q0.T*Quv)
    first_weight,second_weight = s.symbols('w1 w2',positive=True)
    # The recentering factor is field independent, so the physical law
    # normalization cancels it. The weights otherwise remain arbitrary.
    scale = (1+m)**12
    for weight in (first_weight,second_weight):
        assert s.cancel(scale*weight/(scale*(first_weight+second_weight))
                        -weight/(first_weight+second_weight)) == 0
    return {
        'law_change': 'identically zero at the same m',
        'field_independent_body_factor': '(1+m)**(6*V_c)',
        'all_Q_compensation_derivatives_cancel': True,
        'full_mixed_Q_derivative_terms': 4,
        'omitted_crossed_Q_terms_rejected': True,
        'no_connected_mass_score_discarded': True,
    }


def main():
    report = {
        'arithmetic': 'exact SymPy rational and algebraic arithmetic; no floating point',
        'density_and_mass_contacts': symbolic_density_and_contacts(),
        'constants': rational_prices(),
        'full_spin_color_source_fixture': complete_fixture(),
        'same_law_and_Q_marks': normalized_law_and_marks(),
        'all_checks_passed': True,
        'excluded_claims': [
            'No identification of the free reference mass with the physical Ward mass',
            'No normalized interacting source bound',
            'No next-scale Dirichlet-form or local activity closure',
            'No B08 acceptance or score change',
        ],
    }
    encoded = json.dumps(report,indent=2)+'\n'
    (HERE/'complete_mass_recentering_certificate.json').write_text(encoded)
    print(encoded)


if __name__ == '__main__':
    main()
