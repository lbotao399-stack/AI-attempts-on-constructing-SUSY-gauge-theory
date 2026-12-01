"""Exact rank-cost and scalar-after-complement lift controls."""
from itertools import combinations, product
import sympy as S
Q=S.Rational
# Noncommuting native-style real part with negative sector P;
# symmetry multiplying by a fixed skew charge gives the Pfaffian square root.
a=Q(1,8)
for b,c,d in product((1,2),(0,1),(1,3)):
    U=S.Matrix([[-a,c,3],[-c,a+b,d],[-3,-d,a+b]])
    assert (U+U.T)/2==S.diag(-a,a+b,a+b)
    P=S.diag(1,0,0)
    u=U[0,0]-(U[:1,1:]*U[1:,1:].inv()*U[1:,:1])[0]
    v=u+2*a
    assert u>=-a and v*v>=u*u and v>=a
    assert abs(U.det()) <= (U+2*a*P).det()
# Occupation factors, exact canonical doubled rank and all occupations.
eigs=[Q(7,8),Q(9,8),Q(5,3),2,3,4]
active={0,2}
for k in range(len(eigs)+1):
    for state in combinations(range(len(eigs)),k):
        w=S.prod(eigs[i] for i in range(len(eigs)) if i not in state)
        w1=S.prod(eigs[i]+(2*a if i in active else 0)
                  for i in range(len(eigs)) if i not in state)
        assert w<=w1<=w*(1+2*a/min(eigs))**len(active)
# Comass source truncation at exact kernels and small singular pairs.
s=[Q(5),Q(2),Q(7,20),Q(1,100),0];u=Q(1,2)
ns=sum(bool(x<=u) for x in s)
for k in range(len(s)+1):
    for j in range(len(s)-k+1):
        F=lambda k:S.prod(s[:len(s)-k])
        assert int(ns>=k+j)*F(k)<=u**j*F(k+j)
print("8 exact Schur lifts, all 64 canonical occupations, and 21 singular-pair checks pass.")
for v1,v2,c in product((Q(1,3),Q(2,3)),(Q(1,4),Q(1,2)),(0,3)):
    V=S.diag(v1,v2)
    Q0=-V/2+S.Matrix([[1,c],[-c,2]])
    Vs=S.diag(S.sqrt(v1),S.sqrt(v2))
    M=Vs.inv()*Q0*Vs.inv()
    assert (S.eye(2)+M).det()>=abs(M.det())
    assert (Q0+V).det()>=abs(Q0.det())
print("Eight noncommuting soft-mass congruence comparisons pass.")
