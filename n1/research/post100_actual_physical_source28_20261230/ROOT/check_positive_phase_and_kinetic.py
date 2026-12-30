"""Finite exact algebra checks; not an interacting measure, RG or Lean proof."""
from fractions import Fraction as F
from itertools import product, combinations
import sympy as S
def hs2(a):
    return sum(t*t for t in a)  # all real
h=0
for m,k,f,g in product([F(1,5),F(3,7),F(2,3)], [F(1,4),F(3,5),F(7,3)], range(-2,3),range(-2,3)):
    m,k=S.Rational(m),S.Rational(k)
    G=S.diag(1,-1,1,-1); D=S.diag(f,g,f,g)
    A=S.diag(S.Matrix([[0,k],[-k,0]]), S.Matrix([[0,k],[-k,0]]))
    T=(m*S.eye(4)+A).inv()
    p=m*m/(m*m+k*k)
    charge=f-g
    assert S.cancel(m*S.trace(D*G*T)/2-p*charge)==0
    assert S.cancel(m*m*hs2(D*T-T*D)/4-p*(1-p)*charge**2)==0
    h+=1
def psd(M):
    assert M==M.T
    n=M.rows
    return all(M.extract(I,I).det()>=0 for d in range(1,n+1) for I in combinations(range(n),d))
kchecks=0
for m,k,l,t in product([S.Rational(1,5),S.Rational(1,3)], [S.Rational(1,7),S.Rational(2,3),S.Rational(3,2)], [S.Rational(1,4),S.Rational(4,5)], [S.Rational(1,2),S.Rational(3,4),S.Integer(1)]):
    K=(m*S.eye(4)+S.diag(S.Matrix([[0,k],[-k,0]]),S.Matrix([[0,l],[-l,0]]))).inv()
    C=S.Matrix([[S.Rational(1,2),S.Rational(1,3),0,S.Rational(1,5)],[S.Rational(1,7),S.Rational(-1,4),S.Rational(1,2),0]])
    assert psd(S.eye(4)-C.T*C)
    B=t*C
    H=B*K*B.T
    A=(S.eye(2)+H).inv()
    L=(S.eye(2)+t**4*C*K*K.T*C.T).inv()
    assert psd(A.T*A-L/(1+2*m/t**2))
    kchecks+=1
print(f"PASS: {h} exact doubled 2x2 phase mean/variance identities; {kchecks} exact positive kinetic Loewner inequalities.")
