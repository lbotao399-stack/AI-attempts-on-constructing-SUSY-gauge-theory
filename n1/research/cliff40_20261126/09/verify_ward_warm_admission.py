#!/usr/bin/env python3
import sympy as s
from itertools import combinations, product
I= s.I
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
T=[-I*m/2 for m in sig]; eye=s.eye(2)
zero=(0,0,0,0)
def plus(x,ax,sign):
    return tuple(v+(sign if k==ax else 0) for k,v in enumerate(x))
def loop(path,e,U):
    x=zero; K=eye
    for ax,sign in path:
        if sign==1:
            K=K*(U if (x,ax)==e else eye); x=plus(x,ax,1)
        else:
            x=plus(x,ax,-1); K=K*(U.conjugate().T if (x,ax)==e else eye)
    assert x==zero
    return s.simplify(K)
def clover(m,n,e,U):
    p=[[(m,1),(n,1),(m,-1),(n,-1)],[(n,1),(m,-1),(n,-1),(m,1)],[(m,-1),(n,-1),(m,1),(n,1)],[(n,-1),(m,1),(n,1),(m,-1)]]
    mats=[loop(pa,e,U) for pa in p]
    return s.simplify(sum((m-m.conjugate().T for m in mats),s.zeros(2))/8),mats
clovers=0
# Rational SU2 axis rotation: cos(g/2),sin(g/2) represented by rational
# unit-circle points; all four paths, all color/plane orientations exact.
for m,n in combinations(range(4),2):
    e=(plus(zero,n,1),m)
    for a,t in product(range(3),(s.Rational(1,11),s.Rational(2,7),s.Rational(1,2))):
        co=(1-t*t)/(1+t*t); si=2*t/(1+t*t)
        U=co*eye+2*si*T[a]
        assert s.simplify(U.conjugate().T*U)==eye and s.simplify(U.det())==1
        for mm,nn in combinations(range(4),2):
            F,mats=clover(mm,nn,e,U)
            if (mm,nn)==(m,n):
                assert mats[0]==U.conjugate().T and mats[1:]==[eye]*3
                assert F==s.simplify(-si*T[a]/2)
            else: assert F==s.zeros(2)
        clovers+=1
# Euclidean hermitian gamma and actual type of onsite charge-conjugation
# (one standard signed-monomial Clifford basis; not full lattice numerics).
gam=[s.kronecker_product(sig[0],eye),s.kronecker_product(sig[1],eye),s.kronecker_product(sig[2],sig[0]),s.kronecker_product(sig[2],sig[1])]
C=gam[0]*gam[2]
assert C.T==-C and C.conjugate().T*C==s.eye(4)
for m in range(4): assert C*gam[m]*C.inv()==-gam[m].T
controls=0
for m,n in combinations(range(4),2):
    for ell,coef in product(range(4),(s.Rational(1,10),s.Rational(1,6),s.Rational(1,3))):
        G=gam[m]*gam[n]*gam[ell]
        assert G.conjugate().T*G==s.eye(4)
        # local isotropic positive inverse fixture, to test contact congruence
        S=s.Rational(2,3)*C.inv()
        K=s.simplify(coef**2*G*S*G.T)
        assert K.T==-K and K.det()!=0
        assert K.conjugate().T*K==s.Rational(4,9)*coef**4*s.eye(4)
        # skew degree-two exterior coefficients are minus K_ab
        x=s.symbols('x0:4'); coeff={}
        for a,b in combinations(range(4),2):
            coeff[a,b]=-s.Rational(1,2)*(K[a,b]-K[b,a])
            assert coeff[a,b]==-K[a,b]
        assert sum(abs(v) for v in coeff.values())>=s.Rational(2,3)*coef**2
        controls+=1
signs=0
for ell in range(4):
    for seed in range(1,10):
        F=sum((s.Rational(((seed+2*m+3*n)%7)-3,seed+1)*gam[m]*gam[n]*gam[ell] for m,n in combinations(range(4),2)),s.zeros(4))
        assert s.simplify(C.inv()*F.T*C+F.conjugate().T)==s.zeros(4)
        A=s.Rational(2,3)*s.eye(4)
        K=s.simplify(F*A*C.inv()*F.T)
        assert s.simplify(K*C+F*A*F.conjugate().T)==s.zeros(4)
        assert s.simplify(-s.re(s.trace(K*C))-s.Rational(2,3)*s.trace(F*F.conjugate().T))==0
        signs+=1
print(f'PASS {signs} charge-conjugation sign and spin-contraction fixtures')
print(f'PASS {clovers} exact SU2 clover fixtures (all six planes each); {controls} Clifford/charge/contact fixtures; finite algebra only')
