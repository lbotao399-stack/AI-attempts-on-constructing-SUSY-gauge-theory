"""Exact controls for clipped skew singular products and finite log polynomials.
Coordinate minors in a canonical skew block fixture are not a proof of
the full decomposable comass theorem; infinite tails and gauge laws are
not evaluated here.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from math import prod
import sympy as sp

rng=Random(773306)

def pf(A):
    n=A.rows
    assert n==A.cols and n%2==0
    if n==0:return sp.S.One
    ans=0
    for j in range(1,n):
        ids=[k for k in range(1,n) if k!=j]
        ans+=(-1)**(j+1)*A[0,j]*pf(A.extract(ids,ids))
    return sp.expand(ans)

def clipping():
    cases=minors=zeros=0
    for n in range(1,9):
        for _ in range(70):
            s=sorted(Q(rng.randrange(0,13),5) for _ in range(n))
            u=Q(rng.randrange(1,12),6)
            zero=any(v==0 for v in s)
            zeros+=zero
            truth=prod(max(v,u) for v in s)
            shifted=[]
            for k in range(n+1):
                F=prod(s[k:])
                shifted.append(u**k*F)
                # Max over coordinate skew-pair deletions.
                cs=[prod(s[i] for i in range(n) if i not in I)
                    for I in combinations(range(n),k)]
                assert max(cs)==F
                minors+=len(cs)
            assert max(shifted)==truth
            k=sum(v<u for v in s)
            assert shifted[k]==truth
            cases+=1
    return cases,minors,zeros

def scalar_poly():
    t=sp.Symbol('t')
    checks=derivs=tails=0
    for b in (Q(1),Q(9,4),Q(81)):
        for d in range(1,17):
            q=1-t/b
            L=-sum(q**j/j for j in range(1,d+1))
            D=sum(q**j for j in range(d))/b
            assert sp.expand(sp.diff(L,t)-D)==0
            assert sp.expand(t*D-(1-q**d))==0
            assert D.subs(t,0)==d/b
            derivs+=1
            vals=[b*Q(i,12) for i in range(13)]
            evals=[-sum((1-v/b)**j/j for j in range(1,d+1)) for v in vals]
            assert all(a<=c for a,c in zip(evals,evals[1:]))
            checks+=len(vals)-1
            for a,n in product((Q(0),Q(1,4),Q(7,9),Q(99,100)),(1,3,11,30)):
                tail=sum(a**(d+1+j)/Q(d+1+j) for j in range(n))
                assert 0<=tail<=a**(d+1)/(Q(d+1)*(1-a))
                tails+=1
    return checks,derivs,tails

def matrix_words():
    tel=cyc=pert=0
    for _ in range(75):
        def mat():
            return sp.Matrix(3,3,[sp.Rational(rng.randrange(-7,8),4) for _ in range(9)])
        A,B,R=mat(),mat(),mat()
        assert (A+B).T*(A+B)-A.T*A==A.T*B+B.T*A+B.T*B
        pert+=1
        for n in range(9):
            rhs=sum((A**i*(A-B)*B**(n-1-i) for i in range(n)),sp.zeros(3))
            assert A**n-B**n==rhs
            tel+=1
            if n:
                der=sum((A**i*R*A**(n-1-i) for i in range(n)),sp.zeros(3))
                assert der.trace()==n*(R*A**(n-1)).trace()
                # Recurrence for the first coefficient of (A+zR)^n.
                c0,c1=sp.eye(3),sp.zeros(3)
                for j in range(n):
                    c0,c1=c0*A,c1*A+c0*R
                assert c1==der and c0==A**n
                cyc+=1
    return tel,cyc,pert

def pf_coefficients():
    z,w=sp.symbols('z w')
    count=singular=mixed=0
    for _ in range(72):
        # Canonical four-block skew fixture, independent tags z,w on
        # the first two pairs (including coincident z,w on each pair).
        s=[sp.Rational(rng.randrange(0,7),3) for _ in range(4)]
        hs=[sp.Rational(rng.randrange(-4,5),5) for _ in range(4)]
        ks=[sp.Rational(rng.randrange(-4,5),7) for _ in range(4)]
        vals=[a+z*b+w*c for a,b,c in zip(s,hs,ks)]
        A=sp.diag(*[sp.Matrix([[0,v],[-v,0]]) for v in vals])
        P=pf(A)
        assert P==sp.expand(sp.prod(vals))
        # Complete undivided first and mixed coefficients.
        assert P.coeff(z,1).coeff(w,0)==sum(
            hs[i]*sp.prod(s[j] for j in range(4) if j!=i) for i in range(4))
        assert P.coeff(z,1).coeff(w,1)==sum(
            hs[i]*ks[j]*sp.prod(s[k] for k in range(4) if k not in (i,j))
            for i in range(4) for j in range(4) if i!=j)
        assert P.coeff(z,2).coeff(w,0)==sum(
            hs[i]*hs[j]*sp.prod(s[k] for k in range(4) if k not in (i,j))
            for i,j in combinations(range(4),2))
        count+=1
        mixed+=2
        singular+=any(v==0 for v in s)
    # Dense skew perturbation, direct independent minor formula.
    for _ in range(40):
        M=sp.zeros(6);H=sp.zeros(6)
        for i,j in combinations(range(6),2):
            a,b=[sp.Rational(rng.randrange(-3,4),3) for _ in range(2)]
            M[i,j]=a;M[j,i]=-a;H[i,j]=b;H[j,i]=-b
        P=pf(M+z*H)
        minor=sum((-1)**(i+j+1)*H[i,j]*pf(M.extract(
            [k for k in range(6) if k not in (i,j)],
            [k for k in range(6) if k not in (i,j)]))
            for i,j in combinations(range(6),2))
        assert P.coeff(z,1)==minor
        assert pf(M)**2==M.det()
        count+=1
        singular+=pf(M)==0
    return count,singular,mixed

if __name__=='__main__':
    print("clipping cases, coordinate pair minors, zero-singular subset",clipping())
    print("finite monotonicity, derivative, tail",scalar_poly())
    print("ordered telescopes, cyclic derivatives, square perturbations",matrix_words())
    print("Pfaffian polynomials, singular subset, mixed/coincident coefficients",pf_coefficients())
