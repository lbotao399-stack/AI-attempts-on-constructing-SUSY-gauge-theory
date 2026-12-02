#!/usr/bin/env python3
"""Exact full native traces for the transverse heavy-source identities.

All four states and spinor outputs, both arcs and independent histories remain.
This verifies finite algebra, not an interacting Wilson integral or its sign.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

import sympy as s

GROUPS = Counter()
DETAILS = Counter()


def check(value, group):
    if value is not True and value != s.true:
        raise AssertionError(group)
    GROUPS[group] += 1


def equal(a, b, group):
    check(s.expand(a-b) == 0, group)


def nonnegative(a, group):
    a = s.expand(a)
    check(a.is_real is True and a >= 0, group)


def add(*xs):
    return [sum((x[a] for x in xs), s.zeros(4)) for a in range(4)]


def scale(z, x):
    return [z*m for m in x]


def rows(m, x):
    return [sum((m[a,b]*x[b] for b in range(4)), s.zeros(4)) for a in range(4)]


def same_mark(x, y, group):
    for a in range(4):
        check((x[a]-y[a]).applyfunc(s.expand) == s.zeros(4), group)


GAMMA = s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
EPSILON = s.Matrix([[0,1],[-1,0]])
COHERENT = s.BlockMatrix([[s.zeros(2), EPSILON],[-EPSILON,s.zeros(2)]]).as_explicit()
U_MINUS = s.Matrix([1,1,-1,-1])/2
U_PLUS = s.Matrix([1,1,1,1])/2
EIGENVALUES = [s.Integer(1),s.Rational(1,2),s.Rational(1,2),s.Integer(1)]
PARITY = s.diag(1,-1,-1,1)
INVERSION = s.diag(1,s.I,-s.I,1)


def pair(u, row, col):
    result = [s.zeros(4) for _ in range(4)]
    reverse = COHERENT*s.conjugate(u)
    for a in range(4):
        result[a][row,col] = u[a]
        result[a][col,row] = reverse[a]
    return result


def derivative(x):
    result = [s.zeros(4) for _ in range(4)]
    for a in range(4):
        for r in range(4):
            for q in range(4):
                result[a][r,q] = (EIGENVALUES[r]/EIGENVALUES[q]-EIGENVALUES[q]/EIGENVALUES[r])*x[a][r,q]/2
    return result


def fixture(n, electric_mode, current_amplitude, null_shift, imaginary, extra):
    t=n//3
    partition=sum(x**n for x in EIGENVALUES)
    def pieces(x,y,clock=t):
        return [s.expand(EIGENVALUES[q]**(n-clock-2)*EIGENVALUES[r]**(clock-2)
                *sum(s.conjugate(x[a][r,q])*y[a][r,q] for a in range(4))/(n**3*partition))
                for r in range(4) for q in range(4)]
    def inner(x,y,clock=t):
        return s.expand(sum(pieces(x,y,clock)))
    chi=add(pair(current_amplitude*U_MINUS,0,1),pair(U_PLUS,3,2))
    dc=derivative(chi)
    nmark=rows(GAMMA,chi)
    electric=add(scale(s.Rational(1,2)+null_shift,chi),
                 scale(electric_mode*s.Rational(2,3),rows(GAMMA,dc)),
                 scale(imaginary,pair(s.I*U_MINUS,0,1)),
                 scale(extra,pair(COHERENT*U_PLUS,0,1)))
    magnetic=add(chi,scale(-1,electric))
    residual=add(dc,scale(s.Rational(3,4),rows(GAMMA,add(electric,scale(-1,magnetic)))))
    c2=inner(chi,chi);c1=inner(chi,nmark)
    gp=-inner(chi,dc);a1=inner(chi,rows(GAMMA,dc))
    weight=gp*s.eye(4)+a1*GAMMA
    def weighted(x,y): return inner(x,rows(weight,y))
    w=weighted(chi,chi)
    gap=gp**2-a1**2
    check(gp>0 and gp>=abs(a1), 'nonzero positive Ward weight')
    check(c2>abs(c1) and w>0,'strict original current and null denominators')
    DETAILS['semidefinite_fixtures' if gap==0 else 'definite_fixtures']+=1
    equal(w,gp*c2+a1*c1,'original Wronskian weight')
    equal(weighted(nmark,nmark),w,'original null current norm')
    equal(weighted(dc,nmark),0,'complex exact null reader')
    equal(weighted(chi,dc),-gap,'original derivative current pairing')
    equal(weighted(chi,nmark),gp*c1+a1*c2,'original current-null pairing')
    for name,x in [('chi',chi),('electric',electric),('magnetic',magnetic)]:
        same_mark([m.H for m in x],rows(COHERENT,x),'complete coherent adjoints')
        same_mark([PARITY*m*PARITY for m in x],scale(-1,x),'complete odd Fock parity')
        same_mark([INVERSION*m*INVERSION.H for m in x],scale(s.I,rows(GAMMA,x)),'complete spatial inversion')
        check(all(m!=s.zeros(4) for m in x),'all original spinor outputs')
    equal(inner(chi,dc),(inner(chi,chi,t+1)-inner(chi,chi,t-1))/2,'complete centered native stencil')
    equal(inner(dc,dc),(inner(chi,chi,t+2)+inner(chi,chi,t-2)-2*c2)/4,'complete neighboring-time derivative domain')
    equal(inner(dc,rows(GAMMA,dc)),(inner(chi,nmark,t+2)+inner(chi,nmark,t-2)-2*c1)/4,'complete neighboring-time other reader')
    tau1=s.re(inner(dc,electric));tau2=s.re(inner(dc,rows(GAMMA,electric)))
    p=s.expand(a1*tau1+gp*tau2)
    delta=s.expand(c1*tau2-c2*tau1)
    difference=add(magnetic,scale(-1,electric))
    s1=s.re(inner(dc,difference));s2=s.re(inner(dc,rows(GAMMA,difference)))
    equal(p,s2*tau1-s1*tau2,'original numerator determinant')
    arrays=[list(map(s.re,pieces(x,y))) for x,y in [
        (dc,electric),(dc,rows(GAMMA,electric)),(dc,difference),
        (dc,rows(GAMMA,difference)),(chi,chi),(chi,nmark)]]
    history_p=sum(arrays[3][i]*arrays[0][j]-arrays[2][i]*arrays[1][j] for i in range(16) for j in range(16))
    history_delta=sum(arrays[5][i]*arrays[1][j]-arrays[4][i]*arrays[0][j] for i in range(16) for j in range(16))
    equal(p,history_p,'two complete independent numerator histories')
    equal(delta,history_delta,'two complete independent determinant histories')
    DETAILS['independent_ordered_history_pairs']+=256
    alpha=weighted(nmark,residual)/w
    transverse=add(residual,scale(-alpha,nmark))
    electric_centered=add(electric,scale(-weighted(chi,electric)/w,chi))
    same_mark(transverse,add(dc,scale(s.Rational(3,2),rows(GAMMA,electric_centered))),'complete transverse heavy mark')
    equal(weighted(transverse,nmark),0,'transverse complex orthogonality')
    equal(weighted(transverse,transverse),weighted(residual,residual)-s.conjugate(weighted(nmark,residual))*weighted(nmark,residual)/w,'full complex Pythagorean subtraction')
    if s.im(alpha)!=0:
        DETAILS['nonreal_null_coefficients']+=1
        check(weighted(residual,residual)-s.re(weighted(nmark,residual))**2/w>weighted(transverse,transverse),'complex subtraction improves real subtraction')
    sources=[electric,magnetic]
    gram=s.Matrix(2,2,lambda i,j:inner(sources[i],sources[j]))
    reader=s.Matrix(2,2,lambda i,j:inner(sources[i],rows(GAMMA,sources[j])))
    matrix=gp*gram+a1*reader;cross=gp*reader+a1*gram
    v=s.expand(matrix.det()/w)
    check(v>0,'strict complete electric transverse variance')
    equal(weighted(electric_centered,electric_centered),v,'full complex electric Schur determinant')
    equal(weighted(rows(GAMMA,electric_centered),rows(GAMMA,electric_centered)),v,'complete readout electric transverse variance')
    derivative_square=weighted(dc,dc)
    transverse_square=weighted(transverse,transverse)
    equal(transverse_square,derivative_square+3*p+s.Rational(9,4)*v,'exact compensated transverse identity')
    lower=s.expand(gap*w/(c2*c2-c1*c1))
    nonnegative(derivative_square-lower,'sharper derivative lower bound')
    nonnegative(lower-gap**2/w,'sharper bound improves old derivative test')
    equal(w*w-(gp*c1+a1*c2)**2,gap*(c2*c2-c1*c1),'exact quotient derivative denominator')
    equal(derivative_square,(gp*(inner(chi,chi,t+2)+inner(chi,chi,t-2)-2*c2)+a1*(inner(chi,nmark,t+2)+inner(chi,nmark,t-2)-2*c1))/4,'exact weighted neighboring-time expression')
    four=sources+[rows(GAMMA,x) for x in sources]
    full=s.Matrix(4,4,lambda i,j:weighted(four[i],four[j]))
    block=s.BlockMatrix([[matrix,cross],[cross,matrix]]).as_explicit()
    for i in range(4):
        for j in range(4): equal(full[i,j],block[i,j],'complete weighted four-reader Gram')
    column=full[:,2]+full[:,3]
    schur=full-column*column.H/w
    projected=[add(x,scale(-weighted(nmark,x)/w,nmark)) for x in four]
    for i in range(4):
        for j in range(4): equal(weighted(projected[i],projected[j]),schur[i,j],'complete four-reader null Schur form')
    equal(weighted(projected[0],projected[0])/w,matrix[0,0]/w-s.conjugate(cross[0,0]+cross[1,0])*(cross[0,0]+cross[1,0])/w**2,'original scalar electric transverse ratio')
    unweighted_four=s.Matrix(4,4,lambda i,j:inner(four[i],four[j]))
    fixture_floor=s.expand(unweighted_four.det()/s.trace(unweighted_four)**3)
    check(fixture_floor>0,'complete four-reader coefficient floor')
    for sign in [-1,1]:
        m=gram+sign*reader-fixture_floor*s.eye(2)
        nonnegative(m[0,0],'both native reader Gram floors')
        nonnegative(m[1,1],'both native reader Gram floors')
        nonnegative(m.det(),'both native reader Gram floors')
    m=matrix-gp*fixture_floor*s.eye(2)
    nonnegative(m[0,0],'weighted plane floor keeps G_plus')
    nonnegative(m[1,1],'weighted plane floor keeps G_plus')
    nonnegative(m.det(),'weighted plane floor keeps G_plus')
    nonnegative(v-gp*fixture_floor/2,'electric quotient lower floor')
    upper=(transverse_square-lower-s.Rational(9,4)*v)/3
    nonnegative(upper-p,'new quantitative numerator upper bound')
    if upper<0: DETAILS['nonvacuous_negative_certificates']+=1
    if p<0 and transverse_square>=derivative_square and upper<0:
        DETAILS['determinant_compensation_gains']+=1
    if imaginary==0 and extra==0 and electric_mode==-1:
        same_mark(residual,scale(s.Rational(3,2)*null_shift,nmark),'exact entire null-shift family')
        equal(transverse_square,0,'null-shift transverse square vanishes')
        equal(p,-s.Rational(2,3)*derivative_square,'null-shift negative numerator remains')
        if weighted(residual,residual)>=derivative_square: DETAILS['whole_residual_test_failures_recovered']+=1
    shift=s.Rational(2,3)
    shifted_e=add(electric,scale(shift,chi))
    t1=s.re(inner(dc,shifted_e));t2=s.re(inner(dc,rows(GAMMA,shifted_e)))
    equal(a1*t1+gp*t2,p,'affine numerator invariance')
    equal(c1*t2-c2*t1,delta+shift*w,'affine physical determinant changes')
    for k in [s.Rational(-1,4),s.Rational(1,3),s.Rational(3,4),s.Rational(7,6)]:
        remainder=add(residual,scale(-k,rows(GAMMA,add(electric,scale(-1,magnetic)))),scale(-(1+s.I),nmark))
        rem_transverse=add(remainder,scale(-weighted(nmark,remainder)/w,nmark))
        same_mark(dc,add(scale(2*k-s.Rational(3,2),rows(GAMMA,electric_centered)),rem_transverse),'one-sided exact complete remainder identity')
        paired=s.re(weighted(rem_transverse,rows(GAMMA,electric_centered)))
        equal(p,(2*k-s.Rational(3,2))*v+paired,'one-sided exact original numerator')
        nonnegative(weighted(rem_transverse,rem_transverse)*v-paired**2,'one-sided complete remainder Cauchy bound')
    DETAILS['fixtures']+=1
    DETAILS['negative_numerators' if p<0 else 'positive_numerators' if p>0 else 'zero_numerators']+=1


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--source-cache',type=Path,required=True)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    sources=json.loads((here/'transverse_heavy_sources.json').read_text())['sources']
    for row in sources:
        data=(args.source_cache/row['commit']/row['path']).read_bytes()
        check(len(data)==row['bytes'],'immutable source byte count')
        check(hashlib.sha256(data).hexdigest()==row['sha256'],'immutable source SHA-256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['git_blob_sha1'],'immutable source Git blob')
    check(GAMMA.H==GAMMA and GAMMA**2==s.eye(4),'native complete gamma matrix')
    check(COHERENT.H==COHERENT and COHERENT**2==s.eye(4),'native coherent matrix')
    check(COHERENT*GAMMA+GAMMA*COHERENT==s.zeros(4),'native coherent anticommutation')
    frame=s.Matrix.hstack(U_MINUS,U_PLUS,COHERENT*U_MINUS,COHERENT*U_PLUS)
    check(frame.H*frame==s.eye(4) and all(x!=0 for x in frame),'complete original spinor frame')
    for n in [36,39,48]:
        for amplitude in [s.Integer(1),s.Integer(2)]:
            for shift in [s.Integer(-3),s.Integer(0),s.Integer(5)]:
                fixture(n,-1,amplitude,shift,s.Integer(0),s.Integer(0))
            fixture(n,-1,amplitude,s.Integer(2),s.Rational(1,3),s.Integer(3))
            fixture(n,1,amplitude,s.Integer(1),s.Rational(2,5),s.Rational(1,2))
            fixture(n,0,amplitude,s.Integer(0),s.Rational(1,3),s.Rational(1,2))
    for n in [36,48]:
        for mode in [-1,1]:
            fixture(n,mode,s.Rational(1,2**(n//6)),s.Integer(2),s.Rational(1,3),s.Rational(1,2))
    check(DETAILS['semidefinite_fixtures']==4,'retained semidefinite boundary fixtures')
    check(DETAILS['nonreal_null_coefficients']>0,'nonvacuous complete complex subtraction')
    check(DETAILS['whole_residual_test_failures_recovered']>0,'nonvacuous null subtraction improvement')
    check(DETAILS['determinant_compensation_gains']>0,'nonvacuous determinant compensation improvement')
    check(all(DETAILS[k]>0 for k in ['negative_numerators','positive_numerators','zero_numerators']),'both signs and retained zero')
    receipt={'status':'PASS','exact_assertions':sum(GROUPS.values()),'groups':dict(sorted(GROUPS.items())),
             'details':dict(sorted(DETAILS.items())),'complete_fock_states_per_fixture':4,'complete_spinor_outputs_per_fixture':4,
             'immutable_source_files':len(sources),'python':sys.version.split()[0],'sympy':s.__version__,
             'proof_sha256':hashlib.sha256((here/'transverse_heavy_residual.md').read_bytes()).hexdigest(),
             'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'source_manifest_sha256':hashlib.sha256((here/'transverse_heavy_sources.json').read_bytes()).hexdigest(),
             'scope':'Full finite native trace algebra and exact source hashes; no physical source/state removal, interacting Wilson integral, actual all-cutoff residual bound, score or Lean claim.'}
    if args.output: args.output.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps(receipt,indent=2,sort_keys=True))


if __name__=='__main__': main()
