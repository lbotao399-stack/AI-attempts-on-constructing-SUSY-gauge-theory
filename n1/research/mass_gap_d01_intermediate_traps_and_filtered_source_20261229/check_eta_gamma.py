#!/usr/bin/env python3
"""Exact symbolic spin and Lie algebra check; no gauge-law claim."""
import sympy as s
I=s.I; Z=s.zeros(2); E=s.eye(2)
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[Z.row_join(-I*p).col_join((I*p).row_join(Z)) for p in P]+[Z.row_join(E).col_join(E.row_join(Z))]
G=g[0]*g[1]*g[2]*g[3]; T=[-I*p/2 for p in P]
def eta(a,i,j):
    if i==j:return 0
    if j==3:return int(a==i)
    if i==3:return -int(a==j)
    return s.LeviCivita(a,i,j)
x=s.symbols('x0:4', real=True); r2=sum(t*t for t in x)
M=[sum((eta(a,i,j)*x[j]*T[a] for a in range(3) for j in range(4)),s.zeros(2)) for i in range(4)]
for i in range(4):
    for j in range(4):
        assert s.simplify(g[i]*g[j]+g[j]*g[i]-2*int(i==j)*s.eye(4))==s.zeros(4)
        RHS=r2*sum((eta(a,i,j)*T[a] for a in range(3)),s.zeros(2))+x[i]*M[j]-x[j]*M[i]
        assert s.simplify(M[i]*M[j]-M[j]*M[i]-RHS)==s.zeros(2)
S=[sum((eta(a,i,j)*g[i]*g[j] for i in range(4) for j in range(4)),s.zeros(4)) for a in range(3)]
for a in range(3):assert s.simplify(S[a]-2*g[a]*g[3]*(s.eye(4)-G))==s.zeros(4)
Pm=(s.eye(4)-G)/2
assert s.simplify(Pm*sum((ss.H*ss for ss in S),s.zeros(4))*Pm-48*Pm)==s.zeros(4)
print('PASS exact 16 Clifford, 16 Lie, 3 spin-symbol and projected spin-norm identities')
