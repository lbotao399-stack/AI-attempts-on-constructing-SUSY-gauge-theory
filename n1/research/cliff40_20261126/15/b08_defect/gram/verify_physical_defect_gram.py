#!/usr/bin/env python3
"""Exact algebra and complete finite thermal fixture for the physical Gram bound.

The 128-state fixture is auxiliary, not a Wilson path integral. It keeps
all six complex modes representing twelve Majorana coordinates, both
states of an auxiliary gauge algebra, all four spinor entries, three
colors and six clover planes. The physical source theorem is analytic.
"""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from functools import lru_cache
import argparse
import hashlib
import json

import sympy as s

ROOT = Path(__file__).resolve().parent
CHECKS = 0
DETAILS = {}


def check(statement):
    global CHECKS
    assert bool(statement)
    CHECKS += 1


def zero(expression):
    check(s.cancel(s.expand(expression)) == 0)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def algebra():
    c1, c2, s1, s2, diagonal = s.symbols('c1 c2 s1 s2 diagonal', real=True)
    gram = s.Matrix([[c2, c1, s2], [c1, c2, s1], [s2, s1, diagonal]])
    zero(gram.det() - ((c2*c2-c1*c1)*diagonal
                      - c2*(s1*s1+s2*s2)+2*c1*s1*s2))
    zero(c2*gram.det() - ((c2*c2-c1*c1)*(c2*diagonal-s2*s2)
                          - (c1*s2-c2*s1)**2))
    dc1, dc2, t1, t2 = s.symbols('dc1 dc2 t1 t2', real=True)
    zero((c1*dc1-c2*dc2-c1*s2+c2*s1
          - 2*(c1*t2-c2*t1)).subs({s1:dc2-2*t1, s2:dc1-2*t2}))
    mass = s.symbols('mass', real=True)
    zero(c1*(-s2-mass*c2)-c2*(-s1-mass*c1)+c1*s2-c2*s1)
    zero(c2*(diagonal+2*mass*s2+mass**2*c2)
         - (-s2-mass*c2)**2 - (c2*diagonal-s2*s2))

    # Independent complete bivariate polynomials retain source, state and
    # counterterm derivatives. They are not a differentiated inequality.
    mass_mark, beta_mark = s.symbols('mass_mark beta_mark', real=True)
    current = 3+mass_mark+2*beta_mark+mass_mark*beta_mark+mass_mark**2
    mixed = -2+3*mass_mark-beta_mark+beta_mark**2+2*mass_mark*beta_mark
    norm = 7-2*mass_mark+beta_mark+3*mass_mark**2+beta_mark**2
    shift = 5+2*mass_mark-3*beta_mark+mass_mark**2+mass_mark*beta_mark
    original = current*norm-mixed**2
    shifted = current*(norm+2*shift*mixed+shift**2*current)
    shifted -= (mixed+shift*current)**2
    for mass_order in range(3):
        for beta_order in range(3-mass_order):
            zero(s.diff(shifted, mass_mark, mass_order, beta_mark, beta_order)
                 - s.diff(original, mass_mark, mass_order, beta_mark, beta_order))
    # Omitting either mixed source term is not an allowed shift identity.
    incomplete = current*(norm+shift*mixed+shift**2*current)
    incomplete -= (mixed+shift*current)**2
    check(s.expand(incomplete-original) != 0)

    partition = s.symbols('partition', nonzero=True, real=True)
    squared = (c1*s2-c2*s1)**2
    bound = (c2*c2-c1*c1)*(c2*diagonal-s2*s2)
    replacement = {x:partition*x for x in [c1,c2,s1,s2,diagonal]}
    zero(squared.subs(replacement, simultaneous=True)-partition**4*squared)
    zero(bound.subs(replacement, simultaneous=True)-partition**4*bound)
    determinant = c1*t2-c2*t1
    zero(determinant.subs({x:partition*x for x in [c1,c2,t1,t2]},
                         simultaneous=True)-partition**2*determinant)

    # Exact sufficient interval, including both signs of the allowed error.
    signal = s.symbols('signal', positive=True)
    for error, endpoint in [(-signal/2,signal/4),(signal/2,3*signal/4)]:
        zero((signal+error)/2-endpoint)
    check(s.Rational(1,4)>0)


def annihilator(mode, modes=6):
    entries = {}
    for state in range(1 << modes):
        if state & (1 << mode):
            sign = (-1)**((state & ((1 << mode)-1)).bit_count())
            entries[(state ^ (1 << mode),state)] = s.Integer(sign)
    return s.SparseMatrix(1 << modes,1 << modes,entries)


def clean(matrix):
    return {key:s.expand(value) for key,value in s.SparseMatrix(matrix).todok().items()
            if s.expand(value) != 0}


def add_columns(columns, coefficients):
    result = []
    for out in range(4):
        entries = {}
        for incoming in range(4):
            factor = coefficients[out,incoming]
            if not factor:
                continue
            for key,value in columns[incoming].items():
                entries[key] = entries.get(key,0)+factor*value
        result.append({key:s.expand(value) for key,value in entries.items()
                       if s.expand(value) != 0})
    return result


def compare_columns(left,right):
    for a in range(4):
        check(set(left[a]) == set(right[a]))
        check(all(s.expand(left[a][key]-right[a][key]) == 0 for key in left[a]))


def adjoint_columns(columns):
    return [{(j,i):s.conjugate(value) for (i,j),value in column.items()}
            for column in columns]


def scaled_columns(columns,factor):
    return [{key:s.expand(factor(*key)*value) for key,value in column.items()
             if factor(*key)*value != 0} for column in columns]


def combine_columns(first,second,first_scale=1,second_scale=1):
    answer = []
    for a in range(4):
        keys = set(first[a]) | set(second[a])
        answer.append({key:s.expand(first_scale*first[a].get(key,0)
                                    +second_scale*second[a].get(key,0))
                       for key in keys
                       if s.expand(first_scale*first[a].get(key,0)
                                   +second_scale*second[a].get(key,0)) != 0})
    return answer


def thermal_fixture():
    annihilation = [annihilator(j) for j in range(6)]
    for j in range(6):
        check((annihilation[j]*annihilation[j].H
               +annihilation[j].H*annihilation[j]) == s.eye(64))
    for j,k in combinations(range(6),2):
        check(annihilation[j]*annihilation[k]+annihilation[k]*annihilation[j]
              == s.zeros(64))
    check(sum(len(annihilation[j].todok()) for j in range(6)) == 6*32)

    epsilon = s.Matrix([[0,1],[-1,0]])
    z = s.zeros(2)
    charge = s.BlockMatrix([[z,epsilon],[epsilon,z]]).as_explicit()
    gamma0 = s.diag(1,1,-1,-1)
    pauli = [s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
    gamma = [gamma0]+[s.BlockMatrix([[z,s.I*p],[-s.I*p,z]]).as_explicit()
                      for p in pauli]
    reflection = -charge*gamma0
    check(-charge.T*reflection == gamma0)
    check(-(charge*gamma0).T*reflection == s.eye(4))
    fields = []
    for color in range(3):
        first,second = annihilation[2*color:2*color+2]
        fields.append([first,second,-second.H,first.H])
    for color in range(3):
        for a in range(4):
            check(fields[color][a].H
                  == sum((reflection[a,b]*fields[color][b] for b in range(4)),
                         s.zeros(64)))

    # Positive even dressing retains pairing contacts and all occupation states.
    # Each pair term has norm at most 1/32; the diagonal is at least one.
    dressing = s.SparseMatrix(s.eye(64))
    for color in range(3):
        first,second = annihilation[2*color:2*color+2]
        dressing += s.Rational(color+1,16)*(first.H*first+second.H*second)
        dressing += (first.H*second.H+second*first)/32
    check(dressing.H == dressing)
    check(1-s.Rational(3,32)>0)
    full_dressing = s.SparseMatrix(s.kronecker_product(s.eye(2),dressing))
    skew = s.Matrix([[0,1],[-1,0]])
    chi = [s.SparseMatrix(128,128,{}) for _ in range(4)]
    electric = [s.SparseMatrix(128,128,{}) for _ in range(4)]
    supercurrent = [s.SparseMatrix(128,128,{}) for _ in range(4)]
    planes = list(combinations(range(4),2))
    for plane,(mu,nu) in enumerate(planes):
        bivector = gamma[mu]*gamma[nu]
        gauge = (plane+1)*skew if mu == 0 else s.Matrix(
            [[plane+1,1],[1,2*plane+3]])
        check(gauge.H == (-gauge if mu == 0 else gauge))
        for color in range(3):
            coefficient = s.Rational((plane+1)*(color+1),17)
            entries = [s.SparseMatrix(s.kronecker_product(gauge,field))
                       for field in fields[color]]
            for out in range(4):
                for incoming in range(4):
                    entry = entries[incoming]
                    if bivector[out,incoming]:
                        term = coefficient*bivector[out,incoming]*entry
                        chi[out] += term
                        if mu == 0:
                            electric[out] += term
                    if (bivector*gamma0)[out,incoming]:
                        supercurrent[out] += coefficient*(bivector*gamma0)[out,incoming]*entry
    chi = [clean(full_dressing*column*full_dressing) for column in chi]
    electric = [clean(full_dressing*column*full_dressing) for column in electric]
    supercurrent = [clean(full_dressing*column*full_dressing) for column in supercurrent]
    compare_columns(adjoint_columns(chi),add_columns(chi,reflection))
    compare_columns(adjoint_columns(supercurrent),add_columns(supercurrent,-reflection))
    compare_columns(supercurrent,combine_columns(add_columns(chi,gamma0),
                    add_columns(electric,gamma0),1,-2))
    check(any((i//64 != j//64) for column in chi for i,j in column))
    check(any(((i%64)^(j%64)).bit_count() >= 3 for column in chi for i,j in column))

    period,time = 15,5
    eigenvalues = []
    for gauge_state in range(2):
        for state in range(64):
            value = s.Rational(2,3)**gauge_state
            for mode in range(6):
                if state & (1 << mode):
                    value *= s.Rational(1,mode//2+2)
            eigenvalues.append(value)
    check(len(eigenvalues) == 128)
    partition = sum(value**period for value in eigenvalues)
    factorized = (1+s.Rational(2,3)**period)
    for color in range(3):
        factorized *= (1+s.Rational(1,color+2)**period)**2
    zero(partition-factorized)
    check(partition>0)

    current4 = scaled_columns(chi,lambda i,j:eigenvalues[i]*eigenvalues[j])
    divergence4 = scaled_columns(supercurrent,
        lambda i,j:(eigenvalues[i]**2-eigenvalues[j]**2)/2)
    compare_columns(adjoint_columns(divergence4),add_columns(divergence4,reflection))

    # The full thermal sums are Gaussian rationals. Accumulating their real
    # and imaginary parts as exact Fractions avoids an enormous unevaluated
    # SymPy sum; every original state and matrix entry is still included.
    @lru_cache(maxsize=None)
    def rational_parts(value):
        real,imaginary = s.expand(value).as_real_imag()
        assert real.is_Rational and imaginary.is_Rational
        return (Fraction(int(real.p),int(real.q)),
                Fraction(int(imaginary.p),int(imaginary.q)))

    thermal_eigenvalues = [Fraction(int(value.p),int(value.q))
                          for value in eigenvalues]
    thermal_partition = Fraction(int(partition.p),int(partition.q))

    @lru_cache(maxsize=None)
    def thermal_weight(i,j,t,width):
        return (thermal_eigenvalues[j]**(period-t-width)
                *thermal_eigenvalues[i]**(t-width))

    def symbolic_fraction(value):
        return s.Rational(value.numerator,value.denominator)

    def pair(first,second,t=time,width=4):
        real_result = Fraction(0)
        imaginary_result = Fraction(0)
        for a in range(4):
            for (i,j),value in second[a].items():
                if (i,j) in first[a]:
                    first_real,first_imaginary = rational_parts(first[a][(i,j)])
                    second_real,second_imaginary = rational_parts(value)
                    weight = thermal_weight(i,j,t,width)
                    real_result += weight*(first_real*second_real
                                           +first_imaginary*second_imaginary)
                    imaginary_result += weight*(first_real*second_imaginary
                                                -first_imaginary*second_real)
        return (symbolic_fraction(real_result/thermal_partition)
                +s.I*symbolic_fraction(imaginary_result/thermal_partition))

    def source_matrix(sink,probe,t=time,width=4):
        matrix = s.zeros(4)
        for a in range(4):
            for b in range(4):
                real_result = Fraction(0)
                imaginary_result = Fraction(0)
                for (i,j),value in sink[a].items():
                    other = probe[b].get((j,i),0)
                    if other:
                        first_real,first_imaginary = rational_parts(other)
                        second_real,second_imaginary = rational_parts(value)
                        weight = thermal_weight(i,j,t,width)
                        real_result -= weight*(first_real*second_real
                                               -first_imaginary*second_imaginary)
                        imaginary_result -= weight*(first_real*second_imaginary
                                                    +first_imaginary*second_real)
                matrix[a,b] = (symbolic_fraction(real_result/thermal_partition)
                    +s.I*symbolic_fraction(imaginary_result/thermal_partition))
        return matrix

    def readouts(matrix):
        return [s.cancel(s.trace(charge*matrix)),
                s.cancel(s.trace(charge*gamma0*matrix))]

    current_matrix = source_matrix(current4,current4)
    c1,c2 = readouts(current_matrix)
    divergence_matrix = source_matrix(divergence4,current4)
    s1,s2 = readouts(divergence_matrix)
    diagonal = readouts(source_matrix(divergence4,divergence4))[1]
    for value in [c1,c2,s1,s2,diagonal]:
        zero(s.im(value))
    gamma_current4 = add_columns(current4,gamma0)
    zero(c2-pair(current4,current4))
    zero(c2-pair(gamma_current4,gamma_current4))
    zero(c1-pair(current4,gamma_current4))
    zero(s2-pair(current4,divergence4))
    zero(s1-pair(gamma_current4,divergence4))
    zero(diagonal-pair(divergence4,divergence4))
    gram = s.Matrix([[c2,c1,s2],[c1,c2,s1],[s2,s1,diagonal]])
    for count in [1,2,3]:
        for indices in combinations(range(3),count):
            check(gram.extract(indices,indices).det()>=0)
    check(c2>0)
    check((c2*c2-c1*c1)*(c2*diagonal-s2*s2)-(c1*s2-c2*s1)**2>=0)

    # Source padding and BOTH original centered differences are checked
    # through the complete thermal trace, at all three actual times.
    compare = source_matrix(chi,chi,time,2)
    check(all(s.cancel(value)==0 for value in compare-current_matrix))
    ss = {t:source_matrix(supercurrent,supercurrent,t,2)
          for t in [time-2,time,time+2]}
    for t in [time-2,time,time+2]:
        self_readout = readouts(ss[t])[1]
        zero(self_readout+pair(supercurrent,supercurrent,t,2))
        check(self_readout<=0)
    actual_dd = source_matrix(divergence4,divergence4,time,4)
    expected_dd = -(ss[time+2]-2*ss[time]+ss[time-2])/4
    check(all(s.cancel(value)==0 for value in actual_dd-expected_dd))
    check(any(value!=0 for value in actual_dd+expected_dd))

    invariant = c2*diagonal-s2*s2
    for mass in [s.Rational(-1,2592),s.Integer(0),s.Rational(1,2592)]:
        defect4 = combine_columns(divergence4,current4,-1,-mass)
        compare_columns(adjoint_columns(defect4),add_columns(defect4,reflection))
        b1,b2 = readouts(source_matrix(defect4,current4))
        defect_diagonal = readouts(source_matrix(defect4,defect4))[1]
        zero(b1+s1+mass*c1)
        zero(b2+s2+mass*c2)
        zero(c2*defect_diagonal-b2*b2-invariant)
        zero((c1*b2-c2*b1)**2-(c1*s2-c2*s1)**2)
    DETAILS.update({
        'fixture_scope':'Auxiliary complete finite thermal algebra, not an interacting Wilson integral.',
        'complex_fermion_modes':6,
        'original_majorana_coordinates':12,
        'full_occupation_states':64,
        'full_auxiliary_gauge_states':2,
        'total_thermal_states':128,
        'spinor_entries':4,
        'colors':3,
        'clover_planes':len(planes),
        'period':period,
        'time':time,
        'all_current_matrix_elements':sum(len(column) for column in chi),
        'nonzero_three_bit_source_transitions_retained':True,
        'current_only_positive_bracket':str(invariant),
        'source_gram_determinant':str(s.factor(gram.det())),
    })


def sources():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check(len(data)==record['bytes'])
        check(hashlib.sha256(data).hexdigest()==record['sha256'])
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              == record['git_blob'])
    DETAILS['immutable_sources'] = len(records)


def run():
    algebra()
    thermal_fixture()
    sources()
    return {
        'status':'PASS','exact_checks':CHECKS,
        'scope':'Actual-model analytic Gram inequality with an auxiliary exact finite algebra replay; B08 open, Wilson40 unchanged.',
        'details':DETAILS,
        'sha256':{
            'physical_defect_gram.md':digest(ROOT/'physical_defect_gram.md'),
            'verify_physical_defect_gram.py':digest(Path(__file__)),
            'source_registry.json':digest(ROOT/'source_registry.json'),
            '../strictness/full_ward_defect_adjoint.md':digest(
                ROOT/'../strictness/full_ward_defect_adjoint.md'),
        }
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    result = run()
    output = ROOT/'physical_defect_gram_certificate.json'
    if args.check:
        if json.loads(output.read_text()) != result:
            raise SystemExit('Certificate mismatch.')
    elif args.write:
        output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        parser.error('Pass --check or --write.')
    print(json.dumps(result,indent=2,sort_keys=True))
