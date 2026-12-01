"""Exact forward slab, local Schur lift, and finite-shell normalization tests."""
import sympy as S
from fractions import Fraction as F
from itertools import product
r=S.Rational
for h,a in product((3,5,7),(r(23,24),r(63,64),r(1))):
    n=4*h
    T=S.zeros(n)
    for i in range(n):T[i,(i+1)%n]=1
    D=a*S.eye(n)-T
    R=list(range(0,n,h)); E=[i for i in range(n) if i not in R]
    q=D.extract(R,R)-D.extract(R,E)*D.extract(E,E).inv()*D.extract(E,R)
    assert q*S.ones(4,1)==(a-a**(-(h-1)))*S.ones(4,1)
    assert D.extract(E,E).inv()[:h-1,h-1:2*(h-1)]==S.zeros(h-1)
    assert D.det()==D.extract(E,E).det()*q.det()
# Noncommuting mass lift can decrease a singular value before Schur.
A=S.Matrix([[-1,5],[-5,1]])
P=S.diag(1,0)
B=A+2*P
diff=B.T*B-A.T*A
assert diff.det()<0
# But after the positive complement is eliminated, scalar lift dominates.
q=A[0,0]-A[0,1]*A[1,0]/A[1,1]
assert q>=-1 and abs(q)<=q+2
assert abs(A.det())<=B.det()
# Exact trace equality before/after grouping with noncommuting positive factors.
L=S.Matrix([[3,1],[1,2]])
L1=L+S.diag(1,2)
for h in (3,5):
    g=L**((h-1)//2)*L1*L**((h-1)//2)
    for j in (2,3,4):
        assert S.trace(g**j)==S.trace((L1*L**(h-1))**j)
print("9 exact slab Schur identities, noncommuting lift trap, and 6 grouped transfer trace identities passed.")
D=S.Matrix([[4,3,1],[-2,5,1],[1,-3,6]])
D1=D.copy(); D1[1,2]+=2;D1[2,1]-=1
R=[0];E=[1,2]
def sc(X):
    return X.extract(R,R)-X.extract(R,E)*X.extract(E,E).inv()*X.extract(E,R)
U=S.eye(1).row_join(-D1.extract(R,E)*D1.extract(E,E).inv())
V=S.eye(1).col_join(-D.extract(E,E).inv()*D.extract(E,R))
assert sc(D1)-sc(D)==U*(D1-D)*V
print("Exact mixed-old/new harmonic-extension difference passed.")
