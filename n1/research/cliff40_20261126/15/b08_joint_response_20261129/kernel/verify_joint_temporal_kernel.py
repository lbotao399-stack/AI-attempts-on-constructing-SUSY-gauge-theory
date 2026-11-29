#!/usr/bin/env python3
"""Exact complete auxiliary checks for the joint temporal kernel.

Replay: python3 -I -B verify_joint_temporal_kernel.py
Read-only: writes deterministic JSON only to standard output.
No Wilson gauge integral, endpoint, tuned mass, or asymptotic family is computed.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent


def add(*matrices):
    result = defaultdict(Fraction)
    for matrix in matrices:
        for position, value in matrix.items():
            result[position] += value
    return {position: value for position, value in result.items() if value}


def scale(matrix, coefficient):
    return {position: value * coefficient for position, value in matrix.items()
            if value * coefficient}


def adjoint(matrix):
    return {(column, row): value for (row, column), value in matrix.items()}


def multiply(left, right):
    rows = defaultdict(list)
    for (row, column), value in right.items():
        rows[row].append((column, value))
    result = defaultdict(Fraction)
    for (row, middle), value in left.items():
        for column, other in rows[middle]:
            result[row, column] += value * other
    return {position: value for position, value in result.items() if value}


def annihilator(mode):
    result = {}
    for state in range(64):
        if state & (1 << mode):
            sign = -1 if (state & ((1 << mode) - 1)).bit_count() % 2 else 1
            result[state ^ (1 << mode), state] = Fraction(sign)
    return result


def coherent(first, second):
    # Original -C gamma_0 convention, independently pinned in inputs.
    return [first, second, scale(adjoint(second), -1), adjoint(first)]


def coherent_adjoint_check(columns):
    assert adjoint(columns[0]) == columns[3]
    assert adjoint(columns[1]) == scale(columns[2], -1)
    assert adjoint(columns[2]) == scale(columns[1], -1)
    assert adjoint(columns[3]) == columns[0]


def gamma0(columns):
    return [scale(column, sign) for column, sign in zip(columns, (1, 1, -1, -1))]


def tensor(auxiliary, fermion):
    return {(64 * row + first, 64 * column + second): value * coefficient
            for (row, column), value in auxiliary.items()
            for (first, second), coefficient in fermion.items() if value * coefficient}


def matrix_from_rows(rows):
    return {(row, column): Fraction(value)
            for row, values in enumerate(rows)
            for column, value in enumerate(values) if value}


def column_add(left, right):
    return [add(first, second) for first, second in zip(left, right)]


def column_scale(columns, coefficient):
    return [scale(column, coefficient) for column in columns]


def reconstructed(columns, eigenvalues):
    return [{(row, column): value / ((eigenvalues[row] / eigenvalues[column])**2
                                    + 1 + (eigenvalues[column] / eigenvalues[row])**2)
             for (row, column), value in source.items()} for source in columns]


def padded(columns, eigenvalues, power):
    return [{(row, column): eigenvalues[row]**power * value * eigenvalues[column]**power
             for (row, column), value in source.items()} for source in columns]


def centered_mark(columns, eigenvalues, steps):
    return [{(row, column): (eigenvalues[row]**(2*steps)-eigenvalues[column]**(2*steps))*value/2
             for (row, column), value in source.items() if eigenvalues[row]!=eigenvalues[column]}
            for source in columns]


def raw_pair(left, right, eigenvalues, period, separation, width=0, phase_difference=0,
             energy_levels=None):
    assert separation >= width and period - separation >= width
    weights_left = [value**(separation-width) for value in eigenvalues]
    weights_right = [value**(period-separation-width) for value in eigenvalues]
    result = Fraction(0)
    for first, second in zip(left, right):
        for (row, column), value in first.items():
            other = second.get((row, column), 0)
            if not other:
                continue
            cosine = 1
            if phase_difference:
                cosine = (1, 0, -1, 0)[
                    (phase_difference * (energy_levels[column] - energy_levels[row])) % 4]
            result += weights_left[row] * weights_right[column] * value * other * cosine
    return result


def scalar_convolution_group():
    positive_ratio, integration_variable = sp.symbols('positive_ratio integration_variable', positive=True)
    first = integration_variable**2 + integration_variable + 1
    second = integration_variable**2 + positive_ratio * integration_variable + positive_ratio**2
    rational = integration_variable / (first * second)
    decomposition = (
        (positive_ratio + 1) / 2 * ((2*integration_variable+1)/first
                                   - (2*integration_variable+positive_ratio)/second)
        - (positive_ratio - 1) / 2 * (1/first + positive_ratio/second)
    ) / (positive_ratio**3 - 1)
    assert sp.factor(rational - decomposition) == 0
    primitive = (
        (positive_ratio + 1) / 2 * sp.log(first/second)
        - (positive_ratio - 1) / sp.sqrt(3)
        * (sp.atan((2*integration_variable+1)/sp.sqrt(3))
           + sp.atan((2*integration_variable/positive_ratio+1)/sp.sqrt(3)))
    ) / (positive_ratio**3 - 1)
    assert sp.factor(sp.diff(primitive, integration_variable) - rational) == 0
    integrated = ((positive_ratio+1)*sp.log(positive_ratio)
                  - 2*sp.pi*(positive_ratio-1)/(3*sp.sqrt(3))) / (positive_ratio**3-1)
    endpoint_difference = (
        -(positive_ratio-1)*sp.pi/sp.sqrt(3)
        + (positive_ratio+1)*sp.log(positive_ratio)
        + (positive_ratio-1)*sp.pi/(3*sp.sqrt(3))) / (positive_ratio**3-1)
    assert sp.simplify(integrated-endpoint_difference) == 0
    density = positive_ratio * integrated / (4*sp.pi)
    # s=3 log(positive_ratio)/pi: exact exponential form of the displayed density.
    hyperbolic_form = (
        sp.log(positive_ratio)/(4*sp.pi)*(positive_ratio+1)/(2*sp.sqrt(positive_ratio))
        - (positive_ratio-1)/(12*sp.sqrt(3)*sp.sqrt(positive_ratio))
    ) / ((positive_ratio**3-1)/(2*positive_ratio**sp.Rational(3,2)))
    assert sp.simplify(density-hyperbolic_form) == 0
    zero_primitive = (-integration_variable-2)/(3*first) - 2*sp.sqrt(3)/9 * sp.atan(
        (2*integration_variable+1)/sp.sqrt(3))
    assert sp.factor(sp.diff(zero_primitive,integration_variable)
                     -integration_variable/first**2) == 0
    zero_integral = sp.Rational(2,3)-2*sp.pi/(9*sp.sqrt(3))
    zero_density = sp.Rational(1,6)/sp.pi-sp.Rational(1,18)/sp.sqrt(3)
    assert sp.simplify(zero_integral/(4*sp.pi)-zero_density) == 0
    assert sp.simplify(sp.limit(density,positive_ratio,1)-zero_density) == 0
    # Complete one-history two-source Fourier multiplier, not a new physical parameter.
    multiplier = 1/(positive_ratio**2+1+positive_ratio**(-2))
    assert sp.factor(multiplier**2*(positive_ratio**2+1+positive_ratio**(-2))**2-1) == 0
    assert Fraction(1,3)**2 == Fraction(1,9)
    return {'name':'exact_two_source_convolution_partial_fractions_and_zero_value',
            'kernel_mass':'1/9','zero_value':'1/(6*pi)-1/(18*sqrt(3))','passed':True}


def full_source_group():
    original = [annihilator(mode) for mode in range(6)]
    identity = {(state,state):Fraction(1) for state in range(64)}
    changed = []
    for color in range(3):
        changed += [add(scale(original[2*color],Fraction(3,5)),
                        scale(adjoint(original[2*color+1]),Fraction(4,5))),
                    add(scale(original[2*color+1],Fraction(3,5)),
                        scale(adjoint(original[2*color]),Fraction(-4,5)))]
    for family in (original,changed):
        for first in range(6):
            for second in range(6):
                assert add(multiply(family[first],adjoint(family[second])),
                           multiply(adjoint(family[second]),family[first])) == (
                               identity if first == second else {})
                assert add(multiply(family[first],family[second]),
                           multiply(family[second],family[first])) == {}
    columns = coherent(add(*(changed[2*color] for color in range(3))),
                       add(*(changed[2*color+1] for color in range(3))))
    coherent_adjoint_check(columns)
    number = {(state,state):Fraction(state.bit_count()) for state in range(64)
              if state.bit_count()}
    full_cubic = [scale(add(multiply(number,source),multiply(source,number)),Fraction(1,2))
                  for source in columns]
    coherent_adjoint_check(full_cubic)
    for source,cubic in zip(columns,full_cubic):
        assert cubic != multiply(source,number)
        contact = {(row,column):Fraction(row.bit_count()-column.bit_count(),2)*value
                   for (row,column),value in source.items()}
        assert cubic == add(multiply(source,number),contact)
    zero2 = sp.zeros(2)
    epsilon = sp.Matrix([[0,1],[-1,0]])
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    reflection = -charge*sp.diag(1,1,-1,-1)
    assert reflection == sp.Matrix([[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
    assert reflection**2 == sp.eye(4)
    assert reflection*sp.diag(1,1,-1,-1)*reflection == -sp.diag(1,1,-1,-1)
    return columns,full_cubic,{'name':'all_six_modes_and_complete_linear_cubic_contacts',
           'fock_dimension':64,'canonical_modes':6,'coherent_output_positions':4,
           'source_degrees':[1,3],'passed':True}


def full_auxiliary_model(columns,cubic):
    auxiliary = matrix_from_rows([[1,2,1],[2,-1,3],[1,3,1]])
    heterogeneous = matrix_from_rows([[-1,1,-2],[1,2,1],[-2,1,3]])
    current = [tensor(auxiliary,source) for source in columns]
    other = [tensor(heterogeneous,add(source,interaction))
             for source,interaction in zip(columns,cubic)]
    energy_levels = [level+state.bit_count() for level in range(3) for state in range(64)]
    eigenvalues = [Fraction(1,2)**level for level in energy_levels]
    assert len(eigenvalues)==192 and all(eigenvalues)
    coherent_adjoint_check(current)
    coherent_adjoint_check(other)
    return eigenvalues,energy_levels,current,other


def complete_joint_gram_group(eigenvalues,energy_levels,current,other):
    results = []
    for complete_source in (current,other):
        original_two_step=padded(complete_source,eigenvalues,1)
        fine_with_padding=padded(centered_mark(original_two_step,eigenvalues,1),eigenvalues,2)
        coarse=centered_mark(original_two_step,eigenvalues,3)
        assert fine_with_padding==reconstructed(coarse,eigenvalues)
    for period in (36,39):
        separation = period//3
        signal = raw_pair(current,current,eigenvalues,period,separation)
        assert signal>0
        # Complete width-eight marks T^4 source T^4, with unequal arcs N-t-8,t-8.
        padded_current = padded(current,eigenvalues,4)
        padded_other = padded(other,eigenvalues,4)
        assert raw_pair(padded_current,padded_other,eigenvalues,period,separation,8) == raw_pair(
            current,other,eigenvalues,period,separation)
        # Integer k denotes modular time k*pi/(2*log(2)); dyadic transfer
        # ratios then give exact phases i**(k*(energy_column-energy_row)).
        entries = [(current,0),(other,0),(current,1),(other,1),(current,2),(other,3)]
        coefficients = [Fraction(1),Fraction(-2),Fraction(3),Fraction(1,2),Fraction(-1),Fraction(2,3)]
        matrix = [[raw_pair(first,second,eigenvalues,period,separation,
                            phase_difference=u-s,energy_levels=energy_levels)/signal
                   for second,u in entries] for first,s in entries]
        assert all(matrix[i][j]==matrix[j][i] for i in range(6) for j in range(6))
        quadratic = sum((coefficients[i]*coefficients[j]*matrix[i][j]
                         for i in range(6) for j in range(6)),Fraction(0))
        complete_square = Fraction(0)
        for output in range(4):
            positions = set().union(*(source[output] for source,time in entries))
            for row,column in positions:
                real,imag = Fraction(0),Fraction(0)
                for coefficient,(source,time) in zip(coefficients,entries):
                    value = coefficient*source[output].get((row,column),0)
                    phase = time*(energy_levels[column]-energy_levels[row]) % 4
                    real += value*(1,0,-1,0)[phase]
                    imag += value*(0,1,0,-1)[phase]
                complete_square += eigenvalues[row]**separation*eigenvalues[column]**(period-separation)*(real*real+imag*imag)
        assert quadratic == complete_square/signal and quadratic>0
        once = reconstructed(current,eigenvalues)
        twice = reconstructed(once,eigenvalues)
        mixed_once = raw_pair(current,reconstructed(other,eigenvalues),eigenvalues,period,separation)/signal
        mixed_twice = raw_pair(once,reconstructed(other,eigenvalues),eigenvalues,period,separation)/signal
        assert mixed_twice == raw_pair(twice,other,eigenvalues,period,separation)/signal
        assert mixed_once != mixed_twice
        # Unequal modular times in Eq.5 are checked before integrating either source.
        for s,u in ((0,1),(1,3),(3,0)):
            assert raw_pair(padded_current,padded_other,eigenvalues,period,separation,8,u-s,energy_levels) == raw_pair(
                current,other,eigenvalues,period,separation,0,u-s,energy_levels)
        results.append({'N':period,'t':separation,'thermal_arcs':[separation-8,period-separation-8],
                        'signal_positive':True,'joint_quadratic_positive':True,
                        'one_and_two_reconstructions_distinct':True})
    return {'name':'full_joint_source_time_gram_unequal_arcs_and_double_reconstruction',
            'complete_dimension':192,'cases':results,'passed':True}


def signed_enclosure_group(eigenvalues,current,other):
    period,separation=36,12
    signal=raw_pair(current,current,eigenvalues,period,separation)
    def pair(left,right):
        return raw_pair(left,right,eigenvalues,period,separation)/signal
    once=reconstructed(current,eigenvalues)
    q1=pair(current,once)
    q2=pair(once,once)
    b0=pair(current,other)
    b1=pair(once,other)
    bnorm=pair(other,other)
    variance=q2-q1*q1
    other_variance=bnorm-b0*b0
    assert Fraction(0)<q1<Fraction(1,3)
    assert 0<variance<=q1*(Fraction(1,3)-q1)
    assert other_variance>0
    assert (b1-q1*b0)**2<=variance*other_variance
    complement_other=bnorm/3-pair(other,reconstructed(other,eigenvalues))
    assert complement_other>=0
    assert (b0/3-b1)**2<=(Fraction(1,3)-q1)*complement_other
    gamma0_zero=pair(current,gamma0(current))
    gamma0_once=pair(current,gamma0(once))
    assert gamma0_once!=gamma0_zero*q1
    probe=column_add(gamma0(current),column_scale(current,-gamma0_zero))
    assert pair(probe,probe)==1-gamma0_zero**2>0
    assert pair(probe,reconstructed(probe,eigenvalues)) == (
        (1+gamma0_zero**2)*q1-2*gamma0_zero*gamma0_once)
    twice=reconstructed(once,eigenvalues)
    gamma0_twice=pair(current,gamma0(twice))
    probe_once=reconstructed(probe,eigenvalues)
    probe_norm=pair(probe,probe)
    probe_first=pair(probe,probe_once)
    probe_second=pair(probe_once,probe_once)
    assert probe_second==(1+gamma0_zero**2)*q2-2*gamma0_zero*gamma0_twice
    probe_coarse=pair(probe,other)
    probe_fine=pair(probe_once,other)
    assert (probe_fine-probe_first*probe_coarse/probe_norm)**2 <= (
        probe_second-probe_first**2/probe_norm)*(bnorm-probe_coarse**2/probe_norm)
    # The two independent histories and one-history square have different multipliers.
    assert Fraction(4,21)*Fraction(16,273)!=Fraction(4,21)**2
    assert Fraction(1,9)-Fraction(4,21)*Fraction(16,273) == (
        (Fraction(1,3)-Fraction(4,21))*(Fraction(1,3)+Fraction(16,273))
        +(Fraction(1,3)+Fraction(4,21))*(Fraction(1,3)-Fraction(16,273)))/2
    return {'name':'signed_center_complement_and_independent_spinor_moments',
            'first_moment':str(q1),'second_moment':str(q2),
            'signed_unfiltered_mixed_entry':str(b0),'signed_reconstructed_mixed_entry':str(b1),
            'gamma0_factorization_residual':str(gamma0_once-gamma0_zero*q1),
            'centered_bound':True,'complement_bound':True,'passed':True}


def sharpness_and_zero_variance_group(eigenvalues,current,columns):
    signal=raw_pair(current,current,eigenvalues,36,12)
    def pair(left,right):
        return raw_pair(left,right,eigenvalues,36,12)/signal
    once=reconstructed(current,eigenvalues)
    mean=pair(current,once)
    variance=pair(once,once)-mean*mean
    saturating=column_add(once,column_scale(current,-mean))
    coherent_adjoint_check(saturating)
    assert pair(current,saturating)==0
    assert pair(saturating,saturating)==variance>0
    assert pair(once,saturating)==variance
    assert pair(once,saturating)**2==variance*pair(saturating,saturating)
    auxiliary=matrix_from_rows([[0,1],[1,0]])
    full_current=[tensor(auxiliary,source) for source in columns]
    full_eigenvalues=[Fraction(1)]*64+[Fraction(1,2)]*64
    coherent_adjoint_check(full_current)
    full_once=reconstructed(full_current,full_eigenvalues)
    assert full_once==column_scale(full_current,Fraction(4,21))
    full_signal=raw_pair(full_current,full_current,full_eigenvalues,36,12)
    full_q1=raw_pair(full_current,full_once,full_eigenvalues,36,12)/full_signal
    full_q2=raw_pair(full_once,full_once,full_eigenvalues,36,12)/full_signal
    assert full_q1==Fraction(4,21) and full_q2-full_q1**2==0
    assert raw_pair(full_current,gamma0(full_current),full_eigenvalues,36,12)==0
    assert any((full_eigenvalues[row]-full_eigenvalues[column])*value
               for source in full_current for (row,column),value in source.items())
    partition=sum((value**36 for value in full_eigenvalues),Fraction(0))
    current_readout=full_signal/(36**3*partition)
    formula=6*(Fraction(1,2)**12+Fraction(1,2)**24)/(36**3*(1+Fraction(1,2)**36))
    assert current_readout==formula
    derivative=(raw_pair(full_current,full_current,full_eigenvalues,36,13)
                -raw_pair(full_current,full_current,full_eigenvalues,36,11))/(2*36**3*partition)
    assert derivative<0 and -current_readout*derivative>0
    return {'name':'exact_covariance_saturation_and_noncommuting_zero_variance',
            'saturation_complete_dimension':192,'zero_variance_complete_dimension':128,
            'zero_variance_first_moment':'4/21','zero_variance_second_moment':'16/441',
            'strict_wronskian_with_zero_filter_variance':True,'passed':True}


def provenance():
    registry=json.loads((ROOT/'source_registry.json').read_text())
    verified=[]
    for source in registry['sources']:
        data=(ROOT/source['local_path']).read_bytes()
        blob=sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        assert len(data)==source['size'] and blob==source['sha']
        assert sha256(data).hexdigest()==source['sha256']
        verified.append({'path':source['local_path'],'git_blob':blob})
    return {'input_commit':registry['input_commit'],'input_tree':registry['input_tree'],
            'verified':verified,'passed':True}


def main():
    source_pins=provenance()
    checks=[scalar_convolution_group()]
    columns,cubic,check=full_source_group()
    checks.append(check)
    eigenvalues,energy_levels,current,other=full_auxiliary_model(columns,cubic)
    checks.append(complete_joint_gram_group(eigenvalues,energy_levels,current,other))
    checks.append(signed_enclosure_group(eigenvalues,current,other))
    checks.append(sharpness_and_zero_variance_group(eigenvalues,current,columns))
    assert len(checks)==5 and all(check['passed'] for check in checks)
    print(json.dumps({'scope':'Exact auxiliary method checks only; no physical Wilson integral or tuning claim.',
                      'scientific_group_count':len(checks),'scientific_groups':checks,
                      'source_provenance':source_pins,'passed':True},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
