#!/usr/bin/env python3
"""Exact small graph checks of the rooted resolvent/electric proof."""
import sympy as s

n = 4
es = [(0,1),(1,2),(1,3),(2,3)]
I = s.eye(3)
rots = [
    I,
    s.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),
    s.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
    s.diag(-1,-1,1),
]
axes = [s.Matrix(3,3,lambda i,j:s.LeviCivita(k,i,j)) for k in range(3)]
mu2 = s.Rational(1,4)

def block(A,k,j):
    return A[3*k:3*k+3,3*j:3*j+3]

def diff(R):
    D=s.zeros(3*len(es),3*n)
    for k,(x,y) in enumerate(es):
        D[3*k:3*k+3,3*x:3*x+3]=I
        D[3*k:3*k+3,3*y:3*y+3]=-R[k]
    return D

def norm2(A):
    return s.trace(A.T*A)

D=diff(rots)
L=D.T*D
G=(L+mu2*s.eye(3*n)).inv()
scalarD=s.zeros(len(es),n)
for k,(x,y) in enumerate(es):
    scalarD[k,x],scalarD[k,y]=1,-1
G0=(scalarD.T*scalarD+mu2*s.eye(n)).inv()
gauge=[rots[1],rots[2],I,rots[3]]
H=s.diag(*gauge)
DH=diff([gauge[x]*U*gauge[y].T for (x,y),U in zip(es,rots)])
assert DH.T*DH==H*L*H.T
assert (DH.T*DH+mu2*s.eye(3*n)).inv()==H*G*H.T
checks=2
for x in range(n):
    Gx=G[:,3*x:3*x+3]
    assert norm2(Gx)<=3*(G0**2)[x,x]
    # All leading minors of the actual root block are positive.
    M=block(G,x,x)
    assert all(M[:j,:j].det()>0 for j in range(1,4))
    checks+=2
assert s.trace(G)<=3*s.trace(G0)
assert norm2(D*G)==s.trace(G*L*G)<=s.trace(G)
checks+=2
first=second=full=0
for ei,(x,y) in enumerate(es):
    for J in axes:
        dD=s.zeros(3*len(es),3*n)
        dD[3*ei:3*ei+3,3*y:3*y+3]=-J*rots[ei]
        ldot=dD.T*D+D.T*dD
        gdot=-G*ldot*G
        assert gdot*(L+mu2*s.eye(3*n))+G*ldot==s.zeros(3*n)
        A=G*dD.T*D*G
        B=G*D.T*dD*G
        assert gdot==-A-B
        first+=norm2(A)
        second+=norm2(B)
        full+=norm2(gdot)
        checks+=2
diag=max(norm2(G[:,3*x:3*x+3]) for x in range(n))
# Each generator has norm one; three axis sums give this safe factor.
assert first<=3*diag*norm2(D*G)
assert second<=3*diag*norm2(D*G)
assert full<=2*(first+second)
Gflat=(diff([I]*len(es)).T*diff([I]*len(es))+mu2*s.eye(3*n)).inv()
for r in range(n):
    assert sum((mu2*block(Gflat,x,r) for x in range(n)),s.zeros(3))==I
    checks+=1
checks+=3
print(f"PASS: {checks} exact screened-resolvent and electric-mark checks")
