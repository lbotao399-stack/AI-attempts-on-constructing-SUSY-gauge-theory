"""Geometry and spin/color symmetry checks; not a simulation of the measure."""
import numpy as np
from scipy.linalg import expm
from itertools import product
from functools import reduce
p=np.array([[0,1],[1,0]],complex)
q=np.array([[0,-1j],[1j,0]],complex)
r=np.diag([1.,-1.]).astype(complex)
pauli=(p,q,r)
g0,g1,g2,g3=(np.kron(p,p),np.kron(p,q),np.kron(p,r),np.kron(q,np.eye(2)))
gam=(g0,g1,g2,g3)
J=1j*q
U=expm(1j*(.31*p+.43*q-.54*r))
assert np.allclose(U.conj(),J@U@J.conj().T)
def ad(v):
    return np.array([[(np.trace(a@v@b@v.conj().T)/2).real for b in pauli] for a in pauli])
assert np.allclose(ad(U.conj()),ad(J)@ad(U)@ad(J).T)

root=(0,0,0,0)
def inc_path(x):
    z=root; edges=[]
    for mu,j in enumerate(x):
        for _ in range(j):
            y=tuple(v+(i==mu) for i,v in enumerate(z))
            edges.append((z,y)); z=y
    return edges
def reflect(x):
    return x[:1]+(2-x[1],)+x[2:]
def reflected_path(x):
    return [(reflect(a),reflect(b)) for a,b in inc_path(reflect(x))]
mark=((0,2,0,0),(1,2,0,0))
def mat(path):
    def W(e):
        if e==mark:return ad(U)
        if e==mark[::-1]:return ad(U).T
        return np.eye(3)
    return reduce(np.matmul,map(W,path),np.eye(3))
a,b=mark
can=mat(inc_path(a)).T@mat(inc_path(b))/81
ref=mat(reflected_path(a)).T@mat(reflected_path(b))/81
assert np.allclose(can,np.eye(3)/81) and np.allclose(ref,ad(U)/81)
gap=np.linalg.norm(ref-can,2)
assert gap>0.01

g5=g0@g1@g2@g3
S=1j*g1@g5
C=g0@g2
assert np.allclose(C.T,-C)
assert all(np.allclose(g.T@C,-C@g) for g in gam)
assert np.allclose(S.T@C@S,C) and np.allclose(np.linalg.det(S),1)
assert all(np.allclose(S@g@np.linalg.inv(S),(-1 if i==1 else 1)*g) for i,g in enumerate(gam))
F=g1@g2             # nonzero curvature in plane (1,2)
u=np.array([1,2,3,4]); l=np.array([2,5,-3,8])
u=-1j*u
v=u.T@C@F@l
vprime=(S@u).T@C@(-F)@(S@l)
assert abs(v)>1 and np.allclose(v,vprime)
print("SU2 conjugation inner; reflected forest Gram difference",gap)
print("co-transformed scalar curvature channel",v,vprime)

Vs=[expm(0.2j*v) for v in pauli]
val=lambda x: np.trace(reduce(np.matmul,x,np.eye(2))).real
plus,minus=val(Vs),val([X.conj().T for X in Vs])
assert abs(plus-minus)>0.02
print("individual link inversion, noncommuting plaquette traces",plus,minus)
