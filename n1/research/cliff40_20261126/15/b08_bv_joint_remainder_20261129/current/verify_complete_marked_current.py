#!/usr/bin/env python3
"""Exact method checks for the full marked-current trace comparison.

Three primary method groups. The finite trace examples are auxiliary
algebra calculations, not evaluations of an original Wilson lattice.
Every example retains all four spinor outputs, three color labels and
all 64 occupations of six canonical modes. No physical sign is inferred.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
SOURCE_BLOBS = {
    'inputs/complete_current_transfer.md': '6ddfebdf8bf9503cf610cc08bca8af00546bdbca',
    'inputs/complete_current_coherent_adjoint.md': 'fea56c07aefea11f69174a4652f3d9c40f340e37',
    'inputs/finite_character_coefficients.md': 'ba54a0a49b0010a291bbb33ec7a01e753ad82a30',
    'inputs/finite_character_positive_weight.md': 'fbcaf4d4f7c304e27e3294d43236f4d3d2773744',
    'inputs/complete_electric_commutator_anchor.md': '5b013f1017b0f2960e0758a0222da8b881785814',
}


def equal(a, b):
    if isinstance(a, sp.MatrixBase):
        assert a.shape == b.shape
        assert all(sp.expand(x) == 0 for x in a-b)
    else:
        assert sp.expand(a-b) == 0


def source_checks():
    registry = json.loads((HERE/'source_provenance.json').read_text())
    assert registry['input_commit'] == '24f76c47a2763848e40f95aaaa58f7ffc485c0eb'
    assert set(SOURCE_BLOBS) == {x['local_path'] for x in registry['sources']}
    for entry in registry['sources']:
        data = (HERE/entry['local_path']).read_bytes()
        assert len(data) == entry['bytes']
        assert hashlib.sha256(data).hexdigest() == entry['sha256']
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == entry['git_blob'] == SOURCE_BLOBS[entry['local_path']]
    return {'exact_PR230_source_blobs': len(SOURCE_BLOBS), 'passed': True}


def characters(max_label, x):
    values = [sp.Integer(1), 2*x]
    for n in range(1,max_label):
        values.append(sp.expand(2*x*values[-1]-values[-2]))
    return values[:max_label+1]


def bessel_series(order, beta, maximum_power):
    return sum((beta/2)**(2*k+order)/(math.factorial(k)*math.factorial(k+order))
               for k in range((maximum_power-order)//2+1)) if order <= maximum_power else sp.Integer(0)


def complete_electric_boundary():
    x, beta = sp.symbols('x beta', real=True)
    chars = characters(9,x)
    cases=[]
    # The common exp(-beta) is removed from every term, not changed.
    for cutoff in (0,1,2,4,7):
        maximum_power = 16
        kernel = sp.expand(sum(2*(n+1)*bessel_series(n+1,beta,maximum_power+1)*chars[n]/beta for n in range(cutoff+1)))
        boundary = bessel_series(cutoff+1,beta,maximum_power)*sp.diff(chars[cutoff+1],x)
        boundary += bessel_series(cutoff+2,beta,maximum_power)*sp.diff(chars[cutoff],x)
        residual = sp.Poly(sp.expand(sp.diff(kernel,x)-beta*kernel+boundary),beta)
        for exponent in range(maximum_power+1):
            equal(residual.nth(exponent),0)
        cases.append({'cutoff':cutoff,'all_beta_coefficients_through':maximum_power})

    left_kernel,right_kernel,left_derivative,right_derivative,left_force,right_force = sp.symbols('kL kR dkL dkR xL xR',commutative=True)
    source = sp.Symbol('complete_fermion_source',commutative=False)
    derivative_mark = -left_derivative*source*right_kernel+left_kernel*source*right_derivative
    correction = (left_derivative-beta*left_force*left_kernel)*source*right_kernel-left_kernel*source*(right_derivative-beta*right_force*right_kernel)
    actual = beta*left_kernel*source*right_kernel*(-left_force+right_force)
    equal(derivative_mark+correction,actual)

    # Retain the derivative of the whole nonconstant source matrix in
    # the ordered anticommutator; its commutator with scalar f has 2Df.
    z=sp.symbols('z',real=True)
    complete_source=sp.Matrix([[1+z**2,z+z**3],[2-z,3+2*z**2]])
    test=sp.Matrix([1+z,z**2-z])
    scalar=1+z+z**3
    def ordered_action(vector):
        return (complete_source*vector).diff(z)+complete_source*vector.diff(z)
    equal(ordered_action(scalar*test)-scalar*ordered_action(test),2*sp.diff(scalar,z)*complete_source*test)
    return {
        'group':'complete_electric_mark_boundary_and_contacts',
        'scalar_identity_cases':cases,
        'both_endpoint_corrections_checked':True,
        'ordered_density_source_derivative_retained':True,
        'physical_clover_integral_evaluated':False,
    }


def complete_witness_boundary_orthogonality():
    x=sp.symbols('x',real=True)
    chars=characters(29,x)
    # The complete S^3 radial harmonic equation, not a component of
    # the physical source. Invariant derivatives preserve its label.
    for n,character in enumerate(chars):
        equal((1-x*x)*sp.diff(character,x,2)-3*x*sp.diff(character,x)+n*(n+2)*character,0)
        assert sp.degree(character,x)==n
    moment=lambda degree: sp.Rational(math.factorial(degree),4**(degree//2)*math.factorial(degree//2)*math.factorial(degree//2+1)) if degree%2==0 else sp.Integer(0)
    def integrate(poly):
        return sum(coefficient*moment(exponent[0]) for exponent,coefficient in sp.Poly(poly,x).terms())
    for test_label in range(27):
        for boundary_label in (28,29):
            equal(integrate(sp.expand(chars[test_label]*chars[boundary_label])),0)
    for n in range(30):
        equal(integrate(chars[n]*chars[n]),1)
    assert 0<1<25<26<228
    return {
        'group':'complete_polynomial_witness_boundary_orthogonality',
        'complete_test_highest_weights':[0,1,25,26],
        'radial_harmonic_equations_checked':30,
        'boundary_labels_in_finite_check':[28,29],
        'full_class_orthogonality_pairs':54,
        'general_invariant_derivative_preservation':'proved analytically in the note',
        'actual_q_a_source_integral_evaluated':False,
    }


def canonical_rows():
    # Exact 64-state occupation trace, using all six canonical modes.
    annihilation=[]
    for mode in range(6):
        entries={}
        for occupation in range(64):
            if occupation & (1<<mode):
                entries[(occupation^(1<<mode),occupation)] = (-1)**((occupation&((1<<mode)-1)).bit_count())
        annihilation.append(entries)
    # All entries are the exact integers +/-1.
    dagger=lambda entries:{(j,i):value for (i,j),value in entries.items()}
    rows=[]
    for color in range(3):
        first,second=annihilation[2*color:2*color+2]
        rows.extend([dagger(second),{key:-value for key,value in dagger(first).items()},first,second])
    for i in range(12):
        for j in range(12):
            inner=sum(value*rows[j].get(key,0) for key,value in rows[i].items())
            assert inner==(32 if i==j else 0)
    return 32


def spinor_and_marks():
    pauli=(sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1))
    zero=sp.zeros(2)
    gamma=(sp.diag(1,1,-1,-1),)+tuple(zero.row_join(sp.I*p).col_join((-sp.I*p).row_join(zero)) for p in pauli)
    epsilon=sp.Matrix([[0,1],[-1,0]])
    charge=zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    reflection=-charge*gamma[0]
    equal(reflection.H*reflection,sp.eye(4))
    magnetic=[sp.Matrix([[2,1],[1,3]])/7,sp.Matrix([[1,-1],[-1,2]])/5,sp.Matrix([[3,2],[2,1]])/11]
    electric=[sp.Matrix([[0,1],[-1,0]])*sp.Rational(i+1,5+2*i) for i in range(3)]
    planes=[(1,2),(1,3),(2,3),(0,1),(0,2),(0,3)]
    gauge_matrices=magnetic+electric
    # Each of the 48 matrix entries multiplies one complete canonical
    # row; the canonical trace above contains all occupations.
    mark=[[sp.zeros(2) for _ in range(12)] for _ in range(4)]
    for index,((first,second),gauge) in enumerate(zip(planes,gauge_matrices)):
        clifford=gamma[first]*gamma[second]
        for color in range(3):
            coefficient=sp.Rational(2+index+3*color,7+color)
            for a in range(4):
                for b in range(4):
                    mark[a][4*color+b] += coefficient*clifford[a,b]*gauge
    for a in range(4):
        for color in range(3):
            for b in range(4):
                adjoint=sum((mark[a][4*color+c].H*reflection[c,b] for c in range(4)),sp.zeros(2))
                target=sum((reflection[a,c]*mark[c][4*color+b] for c in range(4)),sp.zeros(2))
                equal(adjoint,target)
    assert all(any(matrix!=sp.zeros(2) for matrix in row) for row in mark)
    return mark


def exact_rational(value):
    value=sp.simplify(sp.expand(value))
    assert value.is_Rational
    return Fraction(int(value.p),int(value.q))


def rational_upper(value, denominator=10**12):
    numerator=-((-value.numerator*denominator)//value.denominator)
    assert value<=Fraction(numerator,denominator)
    return {'upper_integer':numerator,'denominator':denominator}


def complete_three_trace_checks():
    canonical_trace=canonical_rows()
    mark=spinor_and_marks()
    full_root=sp.Matrix([[3,1],[1,2]])/4
    finite_roots={
        'positive_noncommuting':full_root-sp.diag(sp.Rational(1,1024),0),
        'semidefinite_noncommuting':sp.Matrix([[1,1],[1,1]])/4,
    }
    results=[]
    for kind,finite_root in finite_roots.items():
        assert full_root*finite_root!=finite_root*full_root
        assert finite_root[0,0]>0 and finite_root.det()>=0
        for period in (36,39):
            sink=period//3
            left_power=sink-2
            right_power=period-sink-2
            left_full,right_full=full_root**left_power,full_root**right_power
            left_finite,right_finite=finite_root**left_power,finite_root**right_power
            full=sp.Integer(0);finite=sp.Integer(0);cross=sp.Integer(0);defect=sp.Integer(0)
            for row in mark:
                for matrix in row:
                    original=left_full*matrix*right_full
                    comparison=left_finite*(sp.Rational(4095,4096)*matrix)*right_finite
                    full+=(original.H*original).trace()
                    finite+=(comparison.H*comparison).trace()
                    cross+=(original.H*comparison).trace()
                    defect+=((original-comparison).H*(original-comparison)).trace()
            normalization=sp.Rational(canonical_trace,period**3)
            full=exact_rational(normalization*full)
            finite=exact_rational(normalization*finite)
            cross=exact_rational(normalization*cross)
            defect=exact_rational(normalization*defect)
            assert full>0 and finite>0 and defect>=0
            assert defect==full+finite-2*cross
            assert cross*cross<=full*finite
            if kind=='positive_noncommuting':
                assert defect<finite/4
                assert full>finite/4
            results.append({
                'auxiliary_case':kind,
                'period_parameter':period,
                'original_arc_powers':[left_power,right_power],
                'full_transfer_is_square_of_explicit_positive_root':True,
                'finite_transfer_rank_in_gauge_factor':finite_root.rank(),
                'three_trace_identity_exact':True,
                'cross_trace_not_commuted':True,
                'defect_over_finite_center':rational_upper(defect/finite),
                'auxiliary_strict_square_root_margin':defect<finite,
                'physical_center_evaluated':False,
            })
    return {
        'group':'complete_four_spinor_three_trace_comparison',
        'spinor_outputs':4,
        'color_labels':3,
        'canonical_modes':6,
        'canonical_occupations_traced':64,
        'all_curvature_planes_in_auxiliary_columns':6,
        'coherent_adjoint_checked':True,
        'canonical_operator_trace_pairs':144,
        'matrix_coefficient_blocks_per_column_family':48,
        'cases':results,
        'source_for_physical_theorem_replaced':False,
        'scope':'Auxiliary exact operator algebra only; not an original finite-volume Wilson integral.',
    }


def receipt():
    sources=source_checks()
    groups=[complete_electric_boundary(),complete_witness_boundary_orthogonality(),complete_three_trace_checks()]
    return {
        'author':'ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit',
        'human_operator':'Li Botao',
        'input_commit':'24f76c47a2763848e40f95aaaa58f7ffc485c0eb',
        'source_verification':sources,
        'primary_exact_method_groups':len(groups),
        'groups':groups,
        'physical_full_or_character_current_evaluated':False,
        'physical_mixed_three_trace_evaluated':False,
        'strict_raw_corrected_mark_nonzero':'analytic all-period source-specific theorem',
        'strict_propagated_character_current_proved':False,
        'positive_current_relative_margin_proved':False,
        'signed_endpoint_or_determinant_margin_proved':False,
        'new_completion_credit':0,
        'unchanged_reviewed_score':'1011/25 = 40.44',
        'proof_sha256':hashlib.sha256((HERE/'complete_marked_current_comparison.md').read_bytes()).hexdigest(),
        'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'provenance_sha256':hashlib.sha256((HERE/'source_provenance.json').read_bytes()).hexdigest(),
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt',action='store_true')
    args=parser.parse_args()
    result=receipt()
    destination=HERE/'complete_marked_current_receipt.json'
    if args.write_receipt:
        destination.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(destination.read_text())==result
    print(json.dumps({'passed':True,'primary_exact_method_groups':3,'pinned_sources':5,'physical_integrals_evaluated':0,'new_completion_credit':0},sort_keys=True))


if __name__=='__main__':
    main()
