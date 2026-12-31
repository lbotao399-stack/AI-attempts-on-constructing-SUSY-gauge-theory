"""Exact rational matrix comparator fixtures, not physical gauge simulation."""
from fractions import Fraction as F
from random import Random
import sympy as sp

r=Random(84301)
checks=0; singular=0; nonself=0
for L in (3,5,9,27):
    a=sp.Rational(2,L-1);d=sp.Rational(L-3,2*L)
    Q=sp.Matrix([[1,0,0,0],[0,1,0,0]])
    I=sp.eye(2); P=Q.T*Q
    assert d==(1-a)/(L*a)
    for i in range(80):
        # Strict skew perturbation of nonnegative diagonal. Explicit singular
        # unpinned cases have one zero diagonal row with every skew edge absent.
        A=sp.zeros(4) if i%7==0 else sp.diag(*[r.randrange(1,8) for x in range(4)])
        if i%7==0:
            A[1,1]=sp.Rational(2)
            A[2,2]=sp.Rational(3)
            A[3,3]=sp.Rational(4)
            A[1,2]=1;A[2,1]=-1
            assert A.det()==0;singular+=1
        else:
            for j in range(4):
                for k in range(j+1,4):
                    A[j,k]=r.randrange(-4,5);A[k,j]=-A[j,k]
        nonself+=int(A!=A.T)
        M1=A+P;Ma=A+a*P
        K1=Q*M1.inv()*Q.T;Ka=Q*Ma.inv()*Q.T
        assert Ka-K1==(1-a)*K1*Ka==(1-a)*Ka*K1
        X=L*(I-K1);Y=L*a*(I-a*Ka)
        assert (I+d*X)*Y==X==Y*(I+d*X)
        assert X-Y==d*X*Y==d*Y*X
        assert (I+d*X)*(I-d*Y)==I==(I-d*Y)*(I+d*X)
        if i%7==0:
            assert X.det()==0==Y.det()
        checks+=1
print('Exact comparator matrices:',checks,'singular unpinned/Schur subset:',singular,'non-Hermitian subset:',nonself)
for _ in range(1000):
    L=r.randrange(3,100,2); a=F(2,L-1)
    assert 0<a<=1 and a>=F(4,L**3*(L**2-1))
    X=F(r.randrange(200),47);Y=F(r.randrange(200),97)
    assert 32*X+4*L**2*Y<=4*L**2*(a*X+Y)
    assert a*a*X<=X
    B=r.randrange(2*L,400*L);b=(2*B+1)//(4*L)
    assert b>=1 and 2*L*b<=B
    k=r.randrange(b)
    assert 2*L*(k+1)<=B
print('Rational pin-energy and near geometry:',1000)
