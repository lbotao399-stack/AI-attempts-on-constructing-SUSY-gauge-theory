#!/usr/bin/env python3
"""Independent exact arithmetic checks for weighted six-orientation absolute-Pf MGF.
Not a finite verification of the electric transfer itself or analytic Bessel ratio.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import random
rng=random.Random(118906)
nsign=nnegative=nzero=nH=0
for _ in range(360):
    # Correlated finite fixtures, with positive signed vacuum and arbitrary exceptional negatives.
    n=rng.randrange(2,8)
    w=[F(rng.randrange(-8,9),rng.randrange(1,8)) for _ in range(n)]
    w[0]+=sum(abs(x) for x in w)+1
    Z=sum(w); Za=sum(abs(x) for x in w); B=sum(-x for x in w if x<0)
    assert Z>0 and Za==Z+2*B
    f=[F(rng.randrange(1,70),rng.randrange(1,8)) for _ in range(n)]
    if B and _%6==0:
        f=[F(3) if x>=0 else (Z+2*B)*100/B+4 for x in w]
    Es=sum(x*y for x,y in zip(w,f))/Z
    Ea=sum(abs(x)*y for x,y in zip(w,f))/Za
    neg=sum((-x)*y for x,y in zip(w,f) if x<0)
    assert Ea==Z*Es/Za+2*neg/Za
    assert Ea <= abs(Es)+2*B*max(f)/Z
    assert sum(abs(abs(x)/Za-x/Z) for x in w)<=4*B/Z
    nsign+=1;nnegative+=int(Es<0);nzero+=int(B==0)
    # All six factors from one common positive law, with an arbitrary empty group.
    p=[abs(x)/Za for x in w]
    group=[[F(rng.randrange(0,13),rng.randrange(1,8)) for _ in range(n)] for j in range(6)]
    if _%3==0: group[_%6]=[F(1)]*n
    lhs=sum(p[i]*prod(row[i] for row in group) for i in range(n))**6
    rhs=prod(sum(p[i]*row[i]**6 for i in range(n)) for row in group)
    assert lhs<=rhs;nH+=1
assert nnegative and nzero
# Native Haar radial inequality after u=(1−lambda)t; test its square and exact domain.
nrad=0
for lam in (F(0),F(1,40),F(2,7),F(1,2),F(5,6),F(99,100)):
    c=1-lam
    for k in range(101):
        u=2*c*k/100
        assert 0<=u<=2*c<=2
        assert 0<=u*(2-u/c)<=u*(2-u)
        nrad+=1
# Rational upper Taylor remainder bound for -log(1−6s) <= 6s/epsilon.
# x=6s <=1-eps; x term sum with t^k/k and bound omitted tail by x^13/(13(1−x)).
nlog=0
for eps in (F(1,100),F(1,7),F(1,2),F(2,3),F(9,10)):
    for k in range(101):
        x=(1-eps)*k/100;s=x/6
        t=sum(x**j/j for j in range(1,13))+x**13/(13*(1-x))
        assert t<=x/(1-x)<=x/eps
        assert F(3,2)*t<=9*s/eps
        nlog+=1
# Exact exponent algebra. Six independent orientations do not mean six independent random fields.
nbudget=0
for beta,c,eps in product((F(20),F(100),F(1000),F(10000)),(F(1,100),F(1,7),F(1)),(F(1,7),F(1,2),F(3,4))):
    C=F(3,2)/eps
    for k in range(25):
        S=min(c*beta/24,c*beta*beta/(4*C))*F(k,24)
        assert -c*beta*beta+12*beta*S<=-c*beta*beta/2
        assert -c*beta*beta/2+C*S<=-c*beta*beta/4
        parts=[S*F(j,21) for j in range(1,7)]
        assert sum(parts)==S
        assert sum(9*t/eps for t in parts)/6==C*S
        assert all(12*beta*t<=12*beta*S for t in parts)
        nbudget+=1
assert len(list(combinations(range(4),2)))==6
print(f'PASS {nsign} exact signed/absolute normalization checks ({nnegative} negative signed moments; {nzero} no negative mass), {nH} six-way correlated positive Hölder checks, {nrad} SU(2) radial-domain square checks, {nlog} Taylor/log cost bounds, {nbudget} growing exceptional exponent controls')
# Weighted two-cut operator trace, including a finite charged intermediate veto.
import sympy as M
Q=M.Rational;I=M.I;Id=M.eye(4)
xx=M.kronecker_product
ntrace=ncharged=0
for j in range(1,11):
    k=xx(M.Matrix([[2,Q(1,j+2)],[Q(1,j+2),3]]),M.eye(2))
    Rm=xx(M.Matrix([[2,Q(1,j+2)],[Q(1,j+2),3]])+M.eye(2),M.eye(2))
    J=M.diag(M.Matrix([[1,Q(1,j+2)],[0,2]]),M.Matrix([[2,0],[Q(1,j+1),1]]))
    W=M.diag(j,j,2*j+1,2*j+1);C=J*J.T; X=k*C*k
    assert W*J==J*W and Rm*k==k*Rm
    left=M.trace(X**3*Rm*k*J*W*J.T*k*Rm)
    # Glue two genuine K R cuts to the real weighted intermediate site, no R² substitution.
    K=k*k
    right=M.trace((C*K)**2*C*K*Rm*W*C*K*Rm)
    assert left==right
    ntrace+=1
    k=Id;R=xx(M.Matrix([[2,Q(j,j+1)],[Q(j,j+1),2]]),M.eye(2))
    X=C;P=M.diag(1,1,0,0)
    assert P*X==X*P and R*P!=P*R
    true=M.trace(P*X**3*R*W*C*R)
    wrong=M.trace(P*X**3*R*P*W*C*P*R)
    assert true>wrong
    ncharged+=1
# Noncommuting exact SL2(C) polar order and ordered pullback control.
npolar=0
U=M.Matrix([[Q(3,5),Q(4,5)],[-Q(4,5),Q(3,5)]])
V=M.diag(Q(5,13)+I*Q(12,13),Q(5,13)-I*Q(12,13))
for j in range(1,16):
    t=Q(j+10,10);p=M.diag(t,1/t);u=U*V
    g=p*u;gh=g.conjugate().T
    assert (g*gh-p*p).applyfunc(M.simplify)==M.zeros(2)
    assert (u*u.conjugate().T-M.eye(2)).applyfunc(M.simplify)==M.zeros(2)
    assert M.simplify(g.det())==1
    assert (p*u-u*p).applyfunc(M.simplify)!=M.zeros(2)
    h=u*V
    assert (g*V-p*h).applyfunc(M.simplify)==M.zeros(2)
    npolar+=1
A=M.Matrix([[0,1],[-1,0]])/2;B=M.diag(I,-I)/2
x,y=M.symbols('x y');G=(M.eye(2)+y*B)*(M.eye(2)+x*A)*U
assert G.diff(x).diff(y)==B*A*U and B*A!=A*B
# Actual growth radii, per-link split and bounded-incidence algebra; squared radii exact.
ngrowth=0
for h in range(1,41):
    for h1 in range(h+1):
        parts=[q for q in (h1,h-h1) if q]
        import math
        # Divide r out of Cauchy denominator; factorial bound independent of r.
        assert prod(F(math.factorial(q))*F(h,q)**q for q in parts)<=h**h
        ngrowth+=1
print(f'PASS {ntrace} weighted two-cut finite trace identities, {ncharged} nonzero charged-projection vetoes, {npolar} noncommuting SL2 polar controls + ordered pullback, {ngrowth} multi-axis Cauchy factorial splits')
