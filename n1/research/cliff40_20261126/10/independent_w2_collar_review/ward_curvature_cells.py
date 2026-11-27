"""Exact noncommuting Wilson spin-color cell control; no lattice inversion."""
import itertools as it
import sympy as s
R=s.Rational; I=s.I
E=s.eye(3);J=s.eye(4)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
g=[s.diag(1,1,-1,-1)]+[block(s.zeros(2),I*p,-I*p,s.zeros(2)) for p in sig]
def quaternion(t,axis):
    w=(1-t*t)/(1+t*t);v=s.eye(3)[:,axis]*(2*t/(1+t*t))
    x,y,z=v;X=s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
    return (2*w*w-1)*E+2*v*v.T+2*w*X
A=quaternion(R(1,300),0)
B=quaternion(R(1,300),1)
C=A*B-B*A
eps=R(1,2000)
assert C!=s.zeros(3)
assert sum(v*v for v in C)<eps**2 # upper bound Frobenius -> op
assert 1-30*eps>(1-R(1,20)+R(1,25))**2
g0=s.eye(12)
for phases in it.product((I,-I),(1,-1),(1,-1),(1,-1)):
    Ts=[v*U for v,U in zip(phases,(E,A,B,E))]
    W=sum((E-(V+V.H)/2 for V in Ts),s.zeros(3))
    K=sum((s.kronecker_product(gm,(V-V.H)/2) for V,gm in zip(Ts,g)),s.zeros(12))
    D=s.kronecker_product(J,W)-g0+K
    Z=(D.H*D-(1-30*eps)*g0).applyfunc(s.expand)
    assert Z==Z.H
    _, diagonal=Z.LDLdecomposition(hermitian=True)
    assert all(s.simplify(diagonal[i,i])>0 for i in range(12))
print("16 exact AP Fourier cells: noncommuting fixed link rotations, m=-1 squared gap; triangle gives sigma_min >1/25 at m=-1/20")
