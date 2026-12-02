#!/usr/bin/env python3
"""Independent exact full-trace check of the null-reader subtraction.

Reviewer: OpenAI ChatGPT GPT-6 Astra Pro, /root/null_reader_review.
Human operator: Li Botao. Full two-mode Fock space and all four original
spinor outputs are retained. This program does not import an author verifier.
The fixture is finite transfer algebra, not an interacting Wilson integral.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import sympy as s


COUNTS = Counter()
PAIR_PRODUCTS = 0
DELTA_SUCCESSES = 0
I4 = s.eye(4)
GAMMA0 = s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
COHERENT = s.Matrix([[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
TRANSFER = s.diag(1,s.Rational(1,2),s.Rational(1,2),1)
MINUS = s.Matrix([1,1,-1,-1])/2
PLUS = s.ones(4,1)/2


def exact(x):
    return s.cancel(s.expand(x))


def check(condition, group):
    if not bool(condition):
        raise AssertionError(group)
    COUNTS[group] += 1


def source_add(a,b,coefficient=1):
    return [a[k]+coefficient*b[k] for k in range(4)]


def source_scale(coefficient,a):
    return [coefficient*x for x in a]


def spin(matrix,a):
    return [sum((matrix[k,j]*a[j] for j in range(4)),s.zeros(4))
            for k in range(4)]


def derivative(a):
    return [(TRANSFER*x*TRANSFER.inv()-TRANSFER.inv()*x*TRANSFER)/2
            for x in a]


def add_pair(a,even,odd,spinor,coefficient):
    reverse=COHERENT*s.conjugate(spinor)
    for k in range(4):
        a[k][even,odd]+=coefficient*spinor[k]
        a[k][odd,even]+=s.conjugate(coefficient)*reverse[k]


def trace_terms(a,b,n,t):
    """All sixteen ordered state pairs, with every spinor output summed."""
    z=s.trace(TRANSFER**n)
    return [exact(TRANSFER[j,j]**(n-t-2)*TRANSFER[i,i]**(t-2)
                  *sum(s.conjugate(a[k][i,j])*b[k][i,j] for k in range(4))
                  /(n**3*z)) for i in range(4) for j in range(4)]


def inner(a,b,n,t):
    return exact(sum(trace_terms(a,b,n,t)))


def full_source_equal(a,b):
    return all(exact(x-y)==0 for aa,bb in zip(a,b)
               for x,y in zip(aa,bb))


def fixture(n,beta,phase):
    global PAIR_PRODUCTS, DELTA_SUCCESSES
    t=n//3
    electric=[s.zeros(4) for _ in range(4)]
    magnetic=[s.zeros(4) for _ in range(4)]
    add_pair(electric,0,1,MINUS,s.Rational(2,n))
    add_pair(magnetic,0,1,MINUS,-2*s.Rational(n)/(n+beta)*s.Rational(2,n)*phase)
    add_pair(magnetic,3,2,PLUS,1)
    current=source_add(electric,magnetic)
    dcurrent=derivative(current)
    null=spin(GAMMA0,current)
    c2=inner(current,current,n,t)
    c1=inner(current,null,n,t)
    dc2=exact((inner(current,current,n,t+1)-inner(current,current,n,t-1))/2)
    dc1=exact((inner(current,null,n,t+1)-inner(current,null,n,t-1))/2)
    gp=-dc2
    ward_weight=gp*I4+dc1*GAMMA0
    W=exact(c1*dc1-c2*dc2)
    gap=exact(gp**2-dc1**2)
    current_discriminant=exact(c2**2-c1**2)

    def weighted(a,b):
        return inner(a,spin(ward_weight,b),n,t)

    for a in [electric,magnetic,current]:
        check(full_source_equal([x.adjoint() for x in a],spin(COHERENT,a)),
              'complete original coherent adjoints')
        check(all(any(x!=0 for x in row) for row in a),'all four source outputs')
    check(s.trace(TRANSFER**n)==2+s.Integer(2)**(1-n),'ordinary full Fock partition')
    check(exact(inner(current,dcurrent,n,t)-dc2)==0,'literal centered stencil')
    check(exact(inner(current,spin(GAMMA0,dcurrent),n,t)-dc1)==0,
          'literal centered stencil')
    check(gp>abs(dc1),'positive original Ward weight')
    check(W>0 and current_discriminant>0,'positive original current data')
    check(weighted(current,current)==W and weighted(null,null)==W,
          'exact current and null norms')
    check(weighted(dcurrent,null)==0,'complex null reader equality')
    check(weighted(current,dcurrent)==-gap,'exact weighted derivative pairing')
    residual=source_add(dcurrent,spin(GAMMA0,source_add(electric,magnetic,-1)),s.Rational(3,4))
    coefficient=exact(weighted(null,residual)/W)
    transverse=source_add(residual,null,-coefficient)
    check(weighted(null,transverse)==0,'complex optimal subtraction')
    check(exact(weighted(transverse,transverse)-weighted(residual,residual)
                +abs(weighted(null,residual))**2/W)==0,
          'exact Pythagorean residual reduction')
    for shift in [s.Rational(7,3),s.Rational(-4,5)+s.I*s.Rational(2,7)]:
        shifted=source_add(residual,null,shift)
        shifted_transverse=source_add(shifted,null,-exact(weighted(null,shifted)/W))
        check(full_source_equal(shifted_transverse,transverse),'full complex null-shift invariance')
        check(exact(weighted(shifted,shifted)-weighted(transverse,transverse)
                    -W*abs(coefficient+shift)**2)==0,'complex least-squares identity')

    mixed=weighted(current,electric)
    transverse_electric=source_add(electric,current,-exact(mixed/W))
    expected=source_add(dcurrent,spin(GAMMA0,transverse_electric),s.Rational(3,2))
    check(full_source_equal(transverse,expected),'literal transverse heavy source')
    source_gram=s.Matrix([[weighted(a,b) for b in [electric,magnetic]]
                          for a in [electric,magnetic]])
    electric_square=weighted(transverse_electric,transverse_electric)
    check(exact(electric_square-source_gram.det()/W)==0,'complex electric Gram determinant')
    check(exact(electric_square-weighted(electric,electric)+abs(mixed)**2/W)==0,
          'complex electric Schur complement')
    check(electric_square>0,'complete electric transverse nondegeneracy')

    temporal_electric=spin(GAMMA0,electric)
    temporal_super=spin(GAMMA0,source_add(magnetic,electric,-1))
    tau1=s.re(inner(current,spin(GAMMA0,derivative(temporal_electric)),n,t))
    tau2=s.re(inner(current,derivative(temporal_electric),n,t))
    s1=s.re(inner(current,spin(GAMMA0,derivative(temporal_super)),n,t))
    s2=s.re(inner(current,derivative(temporal_super),n,t))
    numerator=exact(s2*tau1-s1*tau2)
    check(exact(numerator-gp*tau2-dc1*tau1)==0,'original Ward determinant')
    check(exact(numerator-s.re(weighted(dcurrent,spin(GAMMA0,electric))))==0,
          'original Ward reader direction')
    affine=s.Rational(7,3)
    shifted_electric=source_add(electric,current,affine)
    shifted_magnetic=source_add(magnetic,current,-affine)
    shifted_temporal_electric=spin(GAMMA0,shifted_electric)
    shifted_temporal_super=spin(GAMMA0,source_add(shifted_magnetic,shifted_electric,-1))
    shifted_tau1=s.re(inner(current,spin(GAMMA0,derivative(shifted_temporal_electric)),n,t))
    shifted_tau2=s.re(inner(current,derivative(shifted_temporal_electric),n,t))
    shifted_s1=s.re(inner(current,spin(GAMMA0,derivative(shifted_temporal_super)),n,t))
    shifted_s2=s.re(inner(current,derivative(shifted_temporal_super),n,t))
    check(exact(shifted_tau1-tau1+affine*gp)==0
          and exact(shifted_tau2-tau2-affine*dc1)==0,'affine original reader response')
    check(exact(shifted_s2*shifted_tau1-shifted_s1*shifted_tau2-numerator)==0,
          'affine numerator invariance')
    check(exact(c1*(shifted_tau2-tau2)-c2*(shifted_tau1-tau1)-affine*W)==0,
          'affine physical denominator changes by original Wronskian')
    check(exact(s.Rational(3,2)*numerator+weighted(dcurrent,dcurrent)
                -s.re(weighted(dcurrent,transverse)))==0,
          'unshortened projected Ward identity')
    check(exact(weighted(transverse,transverse)-weighted(dcurrent,dcurrent)
                -3*numerator-s.Rational(9,4)*electric_square)==0,
          'compensated squared-norm identity')

    cross=weighted(null,current)
    current_transverse=source_add(current,null,-exact(cross/W))
    check(exact(cross-gp*c1-dc1*c2)==0,'exact current null overlap')
    check(exact(W**2-cross**2-gap*current_discriminant)==0,
          'current-reader discriminant identity')
    check(exact(weighted(current_transverse,current_transverse)
                -gap*current_discriminant/W)==0,'exact current Schur denominator')
    check(exact(weighted(current_transverse,dcurrent)+gap)==0,
          'current Schur derivative pairing')
    check(weighted(dcurrent,dcurrent)>=gap*W/current_discriminant,
          'tightened derivative Cauchy lower bound')
    check(gap*W/current_discriminant>=gap**2/W,
          'improvement over unprojected denominator')

    # Exact complete decomposition with a real mass coefficient and an
    # arbitrary complex coefficient of the already null current direction.
    for delta in [s.Rational(-5,2),s.Integer(0),s.Rational(1,2),
                  3*s.Rational(n)/(2*(n+beta))]:
        null_coefficient=2-s.I*s.Rational(3,5)
        difference=spin(GAMMA0,source_add(electric,magnetic,-1))
        remaining=source_add(source_add(residual,difference,-delta),null,-null_coefficient)
        remaining_transverse=source_add(remaining,null,-exact(weighted(null,remaining)/W))
        electric_direction=spin(GAMMA0,transverse_electric)
        check(full_source_equal(dcurrent,source_add(
              source_scale(2*delta-s.Rational(3,2),electric_direction),remaining_transverse)),
              'full mass-shift and null decomposition')
        mixed_remainder=weighted(remaining_transverse,electric_direction)
        check(exact(numerator-(2*delta-s.Rational(3,2))*electric_square
                    -s.re(mixed_remainder))==0,'one-sided exact signed mass criterion')
        remaining_square=weighted(remaining_transverse,remaining_transverse)
        check(exact(remaining_square*electric_square-abs(mixed_remainder)**2)>=0,
              'one-sided mass criterion Cauchy control')
        if delta<s.Rational(3,4) and remaining_square<(s.Rational(3,2)-2*delta)**2*electric_square:
            check(numerator<0,'nonvacuous one-sided negative sign')
            DELTA_SUCCESSES+=1

    # Each independently integrated read is summed before the determinant.
    st2=trace_terms(current,derivative(temporal_super),n,t)
    st1=trace_terms(current,spin(GAMMA0,derivative(temporal_super)),n,t)
    tt1=trace_terms(current,spin(GAMMA0,derivative(temporal_electric)),n,t)
    tt2=trace_terms(current,derivative(temporal_electric),n,t)
    two_histories=exact(sum(s.re(st2[i])*s.re(tt1[j])-s.re(st1[i])*s.re(tt2[j])
                            for i in range(16) for j in range(16)))
    PAIR_PRODUCTS+=256
    check(two_histories==numerator,'all independent ordered history products')

    if phase==1:
        check(full_source_equal(transverse,source_scale(2*s.Rational(n)/(n-beta),dcurrent)),
              'exact projected diagnostic multiplier')
        check(exact(weighted(transverse,transverse)/weighted(dcurrent,dcurrent)
                    -(2*s.Rational(n)/(n-beta))**2)==0,
              'exact projected diagnostic relative norm')
        check(s.sign(numerator)==s.sign(n-beta),'projected diagnostic retains numerator sign')
        check(exact(inner(dcurrent,dcurrent,n,t)-s.Rational(9,16)*c2)==0,
              'both-arc single-gap derivative square')
    else:
        check(s.im(mixed)!=0 and s.im(coefficient)!=0,
              'nonzero imaginary subtraction retained')
    return {'N':n,'beta':str(beta),'phase':str(phase),'numerator_sign':int(s.sign(numerator)),
            'ward_weight_positive':True,'nonzero_imaginary_subtraction':phase!=1}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    check(GAMMA0**2==I4 and COHERENT**2==I4,'original Clifford matrices')
    check(GAMMA0*COHERENT+COHERENT*GAMMA0==s.zeros(4),'original Clifford matrices')
    check((MINUS.row_join(PLUS).row_join(COHERENT*MINUS).row_join(COHERENT*PLUS)).adjoint()
          *(MINUS.row_join(PLUS).row_join(COHERENT*MINUS).row_join(COHERENT*PLUS))==I4,
          'complete four-spinor frame')
    fixtures=[]
    for n in [36,39,48,96]:
        for beta in [s.Rational(n,3),s.Integer(2*n),s.Integer(4*n)]:
            for phase in [s.Integer(1),s.Rational(3,5)+s.I*s.Rational(4,5)]:
                fixtures.append(fixture(n,beta,phase))
    # Exact initial inequality and monotonic three-step ratio for all-period
    # Ward-weight positivity on beta=4 log N for the amplitude2/N diagnostic.
    check(100*2**12>169*36**2,'all-period logarithmic-ray initial budget')
    n=s.symbols('n',integer=True,positive=True)
    check(s.expand(2*n**2-(n+3)**2)==n**2-6*n-9,
          'all-period logarithmic-ray ratio algebra')
    check(36**2-6*36-9>0,'all-period logarithmic-ray monotonicity threshold')
    check(DELTA_SUCCESSES>0,'one-sided sufficient criterion is nonvacuous')
    result={'status':'PASS','exact_assertions':sum(COUNTS.values()),
            'groups':dict(sorted(COUNTS.items())),'fixtures':fixtures,
            'complete_fock_states_per_fixture':4,'original_spinor_outputs_per_fixture':4,
            'complete_independent_history_pairs':PAIR_PRODUCTS,
            'nonvacuous_one_sided_mass_cases':DELTA_SUCCESSES,
            'nonreal_complete_fixtures':sum(x['nonzero_imaginary_subtraction'] for x in fixtures),
            'python_sympy_version':s.__version__,
            'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope':'Independent finite full-trace identities and exact scalar budgets. No interacting Wilson integral, physical uniform residual estimate or score credit.'}
    text=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    print(text,end='')


if __name__=='__main__':
    main()
