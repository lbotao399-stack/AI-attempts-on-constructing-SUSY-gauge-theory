"""Exact one-slice and antipodal source-fiber inequalities."""
import sympy as S
from itertools import product
Q=S.Rational
T=S.Matrix([[5,1,1,0],[1,4,0,1],[1,0,4,1],[0,1,1,3]])
N=8; rho=T**N;norm=S.trace(rho)
marks=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,1],[-1,0]]),S.diag(1,-1)]
G=[(0,1),(2,3)]
for ind in G:
    R=rho.extract(ind,ind)
    for H1,H2 in product(marks, repeat=2):
        X=H1*H2
        assert abs(S.trace(R*X))<=S.trace(R)
        # Relative occupied mass lift M with 0 ≤ M ≤ c I.
        c=Q(1,64); M=S.diag(c,0)
        assert abs(S.trace(R*H1*M*H2))<=c*S.trace(R)
K=T**(N//2)
for g,h in product(G,repeat=2):
    A=K.extract(g,h); w=S.trace(A*A.T)
    for X,Y in product(marks,repeat=2):
        assert abs(S.trace(X*A*Y*A.T))<=w
assert sum(S.trace(K.extract(g,h)*K.extract(g,h).T)
           for g,h in product(G,repeat=2))==norm
print("18 exact conditional marks and mass stabilities; 36 antipodal pointwise HS controls pass.")
s=[Q(1,100),Q(1,4),Q(1,2)];x=S.symbols('x')
from itertools import combinations
full=S.Poly(S.prod(1+x*q for q in s),x)
for n in range(4):
    for occ in combinations(s,n):
        P=S.Poly(S.prod(1+x*q for q in occ),x)
        for j in range(4):
            assert 0<=P.nth(j)<=full.nth(j)<=sum(s)**j/S.factorial(j)
print("Exact conditional occupation mass coefficients and factorial upper bound passed.")
