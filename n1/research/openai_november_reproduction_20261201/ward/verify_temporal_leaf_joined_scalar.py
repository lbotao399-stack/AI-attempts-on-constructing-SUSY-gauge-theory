#!/usr/bin/env python3
"""Exact based orientation, joined identities and equal-energy fixture."""
from itertools import product
import sympy as s

k=s.I
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-k],[k,0]]),s.diag(1,-1)]
I=s.eye(2)
def quat(a):
    return a[0]*I+k*sum((v*m for v,m in zip(a[1:],sig)),s.zeros(2))
def simp(A):
    return A.applyfunc(s.simplify)
def q(A):
    return s.simplify(s.trace(A)/2)
def w(A,a):
    return s.simplify(s.trace(A*sig[a])/(2*k))
def comm(A,B):
    return A*B-B*A
def anti(A,B):
    return A*B+B*A
def kron(A,B): return s.kronecker_product(A,B)
R=s.Rational
units=[
    (1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
    (R(3,5),R(4,5),0,0),(R(1,2),R(1,2),R(1,2),R(1,2)),
]
tests=0
for ux,vx in product(units,repeat=2):
    U,V=quat(ux),quat(vx)
    for a in range(3):
        t=k*sig[a]/2
        out,inc=V*U.H,U.H*V
        assert q(t*out)==-w(out,a)/2
        assert q(inc*t)==-w(inc,a)/2
        assert q(V*(-U.H*t))==+w(out,a)/2
        assert q((-t*U.H)*V)==+w(inc,a)/2
        tests+=4

def skew(n,i,j):
    A=s.zeros(n); A[i,j]=1; A[j,i]=-1; return A
Dg=skew(3,0,2)
Cgs=[skew(3,1,2),skew(3,0,2)+skew(3,1,2)]
D=kron(Dg,I)
H=kron(s.eye(3),sig[0])
for p,Q,diagonal in product((1,2),Cgs,((4,4,1,1,9,9),(4,9,16,25,36,49))):
    C=p*kron(Q,s.diag(1,-1))
    X=s.diag(*diagonal)
    dX=comm(C,X)
    J=comm(D,C)
    assert comm(D,H)==s.zeros(6)
    right=anti(D,X)*H
    left=H*anti(D,X)
    Rjoin=anti(D,dX)*H-comm(C,right)
    Ljoin=H*anti(D,dX)-comm(C,left)
    assert Rjoin==anti(J,X)*H+anti(D,X)*comm(H,C)
    assert Ljoin==comm(H,C)*anti(D,X)+H*anti(J,X)
    assert anti(J,X)*H==anti(J*H,X)+J*comm(X,H)
    assert H*anti(J,X)==anti(H*J,X)+comm(H,X)*J
    assert comm(D,dX)*H-comm(C,comm(D,X)*H)==comm(J*H,X)-J*comm(H,X)+comm(D,X)*comm(H,C)
    Y=s.diag(*(s.sqrt(a) for a in diagonal))
    outer_deriv=comm(C,Y)*right*Y+Y*anti(D,dX)*H*Y+Y*right*comm(C,Y)
    assert outer_deriv-comm(C,Y*right*Y)==Y*Rjoin*Y
    tests+=7

X=kron(s.diag(4,4,1),I)
C=kron(Cgs[0],I)
P=s.diag(1,1,1,1,0,0)
J=comm(D,C)
assert P*C*P==s.zeros(6)
assert P*J*H*P!=s.zeros(6)
assert P*comm(J*H,X)*P==s.zeros(6)
assert P*anti(J*H,X)*P==8*P*J*H*P
tests+=4
# Exact axial modes with fourth roots of unity: based star is transverse.
for long in range(3):
    for z in (k,-k,-1):
        qv=[1,1,1]; qv[long]=z
        for transverse in set(range(3))-{long}:
            assert 1-qv[transverse] == 0
            assert 1+qv[transverse] == 2
            tests+=2
print(f"PASS: {tests} exact based-leaf orientation and joined scalar identities")
