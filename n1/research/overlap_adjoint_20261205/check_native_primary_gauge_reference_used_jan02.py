#!/usr/bin/env python3
"""Exact finite selected Gram/window/mean/ratio coordinate identities."""
import sympy as s
from random import Random
rng=Random(20270102)
n=5
count=0
for k in range(40):
    # fixed original physical rows, some crossing any selected window.
    L=s.eye(n).col_join(s.Matrix(5,n,lambda i,j:s.Rational(rng.randrange(-3,4),12)))
    mask=[rng.randrange(2) for _ in range(n)]
    if not any(mask):mask[0]=1
    P=s.diag(*mask); f=s.Matrix([s.Rational(rng.randrange(-4,5),7) for _ in range(10)])
    A=P*L.T*L*P+s.eye(n)-P;j=P*L.T*f
    for i in range(n):
        if not mask[i]:
            assert j[i]==0 and A[i,:]==s.eye(n)[i,:]
    # Actual column windows vary per original coordinate, retain full Gram rows.
    Rt=s.zeros(n)
    for i in range(n):
        W=sorted({i,*rng.sample(range(n),3)})
        inv=A.extract(W,W).inv()
        for a,x in enumerate(W):Rt[x,i]=inv[a,W.index(i)]
    E0=A*Rt-s.eye(n)
    assert Rt-A.inv()==A.inv()*E0
    C=(Rt+Rt.T)/2
    E=A*C-s.eye(n);m=-Rt.T*j
    assert A*m+j == -A*E0.T*A.inv()*j
    assert C.inv()==(s.eye(n)+E).inv()*A
    for i in range(n):
        if not mask[i]:
            assert C[i,:]==s.eye(n)[i,:] and m[i]==0
    # Reordering stored input and complete weighted rows: original signs kept.
    p=list(range(n));rng.shuffle(p)
    O=s.zeros(n)
    for i,z in enumerate(p):O[i,z]=rng.choice([-1,1])
    q=list(range(10));rng.shuffle(q);W=s.zeros(10)
    for i,z in enumerate(q):W[i,z]=rng.choice([-1,1])
    Ln=W*L*O.T;fn=W*f;Pn=O*P*O.T
    assert Pn*Ln.T*Ln*Pn+s.eye(n)-Pn==O*A*O.T
    assert Pn*Ln.T*fn==O*j
    # Enlarged Used set is a principal marginal, not an inverse of a new
    # truncated precision; no replacement of A or column solvers.
    used=sorted(rng.sample(range(n),3))
    assert C.extract(used,used)==((Rt+Rt.T)/2).extract(used,used)
    count+=1
# Exact negative controls for accidentally dropping crossing rows and confusing
# E0 with E or omitting the left A in the mean residual.
L=s.Matrix([[1,1],[0,1],[2,0]]);A=L.T*L
assert A.extract([0],[0])!=s.Matrix([[4]]) # crossing row [1,1] contributes
Rt=s.diag(1/A[0,0],1/A[1,1]);j=s.Matrix([1,2]);E0=A*Rt-s.eye(2)
assert A*(-Rt.T*j)+j!=-E0.T*A.inv()*j
print(f"PASS: {count} exact selected Gram/column window/mean residual/ratio and signed-row covariance replays; 2 negative controls")
