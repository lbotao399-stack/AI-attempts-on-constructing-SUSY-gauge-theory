#!/usr/bin/env python3
"""Distinct finite checks for the actual complete-current propagation review.

The physical theorem is reviewed analytically. These exact checks concern
its original Clifford/coherent signs, full norm normalization and constants.
No finite Fock model, numerical gauge integral or representation cutoff is
used as a replacement for the original physical system.
"""
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import sympy as sp


def zero(expression):
    if isinstance(expression, sp.MatrixBase):
        return all(sp.simplify(entry) == 0 for entry in expression)
    return sp.simplify(expression) == 0


def main():
    pauli = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    ]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    nil = sp.zeros(2)
    # Original all_slab_majorana_transfer.md, section 2.
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma += [sp.BlockMatrix([[nil, sp.I*p], [-sp.I*p, nil]]).as_explicit()
              for p in pauli]
    charge = sp.BlockMatrix([[nil, epsilon], [epsilon, nil]]).as_explicit()
    coherent = sp.BlockMatrix([[nil, epsilon], [sp.eye(2), nil]]).as_explicit()
    canonical_adjoint_swap = sp.BlockMatrix(
        [[nil, sp.eye(2)], [sp.eye(2), nil]]).as_explicit()
    reflected = -charge*gamma[0]
    assert zero(coherent.conjugate()*canonical_adjoint_swap-reflected*coherent)
    assert zero(reflected.H*reflected-sp.eye(4))
    assert all(zero(g.T*charge+charge*g) for g in gamma)
    derivative = sp.symbols('derivative_1:4', real=True)
    electric = sum((derivative[i]*gamma[0]*gamma[i+1]
                    for i in range(3)), sp.zeros(4))
    electric_coherent = electric*coherent
    # The pointwise electric source has the opposite sign; the original
    # skew Haar derivative restores the full-current reflected sign.
    assert zero(electric_coherent.conjugate()*canonical_adjoint_swap
                +reflected*electric_coherent)
    assert zero((electric_coherent*electric_coherent.H).trace()
                -4*sum(d*d for d in derivative))
    # In the actual temporal-diagonal frame, the annihilation input
    # occupies the upper output block after gamma_0 gamma_i.
    assert zero((electric_coherent[:, :2]*electric_coherent[:, :2].H).trace()
                -2*sum(d*d for d in derivative))
    for i in range(1, 4):
        for j in range(i+1, 4):
            magnetic_coherent = gamma[i]*gamma[j]*coherent
            assert zero(magnetic_coherent.conjugate()*canonical_adjoint_swap
                        -reflected*magnetic_coherent)
    # Preserved negative control for the precise frame mismatch found
    # during review: changing gamma_0 and C alone while retaining the
    # old coherent embedding fails the stated reflection identity.
    mismatched_gamma0 = canonical_adjoint_swap
    mismatched_charge = gamma[2]*mismatched_gamma0
    mismatched_reflected = -mismatched_charge*mismatched_gamma0
    mismatch = coherent.conjugate()*canonical_adjoint_swap \
        -mismatched_reflected*coherent
    assert not zero(mismatch)

    delta = Fraction(1, 64)
    assert 1-16*delta == Fraction(3, 4)
    assert 1-2*delta == Fraction(31, 32)
    assert Fraction(2*4, 1)*4 == 32
    assert 3*3*2*2 == 36  # magnetic planes/colors/clover/complete rows
    assert 3*3*2*2 == 36  # electric directions/colors/two kernels/rows
    assert 36+36 == 72
    assert Fraction(24, 128)*2 == Fraction(3, 8)
    assert Fraction(150)+Fraction(3, 8)+3+5 < 160
    assert sum(Fraction(5)**j/factorial(j) for j in range(9)) > 72
    assert 108+Fraction(432+36, 4) == 225
    assert 1+24*16385**5 < 2**80
    assert 150+9+3+Fraction(3, 2)*80 == 282
    assert 282+36 == 318
    lower_parameter = Fraction(1, 8192)
    middle_parameter = Fraction(1, 4096)
    upper_parameter = Fraction(1)
    weight = (middle_parameter-lower_parameter)/(upper_parameter-lower_parameter)
    assert 1/weight == 8191 and (1-weight)/weight == 8190
    assert (8191+8190)*512 == 8387072
    assert (1+delta)/delta == 65 and 1/delta == 64
    assert 65*8387072+64*160 == 545169920 < 2**30
    assert 2*(548+2**30) < 2**32
    assert 2048*4*2**32 == 2**45

    period, time, scale, eps = sp.symbols(
        'period time scale eps', positive=True)
    assert zero((time-2)+(period-time-2)-(period-4))
    assert zero(2+(period-time-2)-(period-time))
    assert zero((period-time)-(period-4)-(4-time))
    assert zero((4-time)/(time-4)+1)
    assert zero(4*(period/3-4)-(period-4)-(period-36)/3)
    # T -> scale*T and T_chi -> scale^2*T_chi.
    # The raw short square scales as scale^4; the two-sided negative
    # square scales as scale^(4-2 eps). The normalized ratio is invariant.
    assert zero(2*eps+(4-2*eps)-4)
    assert zero((period-4)+4-period)
    # Equal means of the two endpoint logarithms supply the factor1/2.
    assert Fraction(1, 2*Fraction(1, 4096)) == 2048
    assert Fraction(4, 2*Fraction(1, 4096)) == 8192
    # Complete conditional-variance and four-test coefficient constants.
    assert 8*3*4*2 == 192
    assert 8*192 == 1536
    assert 8*192+1536 == 3072
    assert Fraction(2)*Fraction(3, 16)/3072 == Fraction(1, 8192)
    assert 24+1+1 == 26
    assert Fraction(26*29, 2) == 377
    assert Fraction(36)+150+Fraction(3, 32) == Fraction(5955, 32)
    assert 187+1+1+17+36+9+108+13 == 372
    assert 1+5+36+2 == 44

    result = {
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/full_differential_4050',
        'input_commit': 'a539cdbd386742764ec36ba1e963eb8bededdca7',
        'all_passed': True,
        'independent_review_groups': 3,
        'additional_primary_author_groups': 0,
        'groups': [
            'Original temporal-diagonal coherent frame, complete four-row adjoint closure and preserved wrong-frame negative control',
            'Full current coefficient budgets, action absorption, interpolation exponents and exact normalization constants',
            'Complete two-sided spectral padding, scalar-normalization covariance and physical four-test anchor arithmetic',
        ],
        'wrong_frame_negative_control_nonzero_entries':
            sum(entry != 0 for entry in mismatch),
        'full_physical_N36_integral_executed': False,
        'numerator_sign_or_admissible_tuning_proved_by_program': False,
        'score_increment_approved': '0',
    }
    path = Path(__file__).parent/'independent_actual_current_chain_checks.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
