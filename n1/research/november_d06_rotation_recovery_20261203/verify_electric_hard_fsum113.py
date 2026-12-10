#!/usr/bin/env python3
"""Exact relative-site Casimir algebra, thermal bridge and Gauss-safe moment check."""
from random import Random
import sympy as S
rng=Random(1134)
I=S.eye(4)
P=S.diag(1,0,1,0) # a physical subspace; first derivatives can leave it
def comm(A,B): return A*B-B*A
def trp(A):return S.trace(P*A)
def skew(a,b):return S.Matrix([[0,a,0,0],[-a,0,0,0],[0,0,0,b],[0,0,-b,0]])
def zero(M):return M==S.zeros(M.rows,M.cols)
count=0
for _ in range(32):
    a,b=rng.sample(range(1,6),2)
    D=skew(a,b); A=-D**2
    s,t=rng.sample(range(1,6),2)
    Khalf=S.diag(s,s,t,t);K=Khalf**2
    assert zero(comm(D,K)) and zero(comm(A,P))
    assert not zero(comm(D,P))
    # J invertible, commutes physical projector, not necessarily D/K.
    J=S.eye(4)
    J[0,2]=S.Rational(rng.randint(1,5),3)
    J[1,3]=S.Rational(rng.randint(1,5),4)
    J[2,2]=rng.randint(1,5); J[3,3]=rng.randint(1,5)
    Ji=J.inv()
    C=J*J.T;Y=J.T*Khalf
    X=Y.T*Y;T=Y*Y.T
    G=Ji*comm(D,J)
    assert D*Y==Y*D+G.T*Y
    assert A*Y==Y*A-2*G.T*D*Y+(G.T**2-comm(D,G.T))*Y
    for n in (2,3,4):
        Z=trp(X**n);assert Z==trp(T**n)>0
        assert comm(A,comm(A,X))==Khalf*comm(A,comm(A,C))*Khalf
        R=Ji*comm(A,comm(A,C))*Ji.T
        L=Ji*A*J;B=(L+L.T)/2;H=(L-L.T)/2
        assert R==4*H*H+2*comm(B,H)
        assert trp(X**(n-1)*comm(A,comm(A,X)))==trp(T**n*R)
        assert trp(X**(n-1)*comm(A,comm(A,X)))>=0
        assert trp(T**n*H**2)<=0
        for k in (1,2):
            W=(I+A)**k
            # Gauge-invariant Casimir powers commute P, so the thermal
            # paired AM-GM sum is within the exact same physical trace.
            assert zero(comm(W,P))
            assert trp(X**(n-1)*W*X*W)<=trp(X**n*W*W)
        count+=1
# Countercontrol: applying a trace AM-GM symmetry after one nonphysical
# derivative is invalid; it would convert a physical weight to an outside
# eigenstate. This is not a Wilson model, only the projection bookkeeping.
X=S.diag(1,17,1,17);D=skew(1,1)
assert trp(X*D.T*X*D)>trp(X**2*D.T*D)
print(f"PASS: {count} exact relative-site projected thermal fixtures, oriented Casimir derivative identity, gauge-invariant power AM-GM and nonphysical derivative countercontrol")
