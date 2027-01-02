"""Ordered four/six-slot saturation, shrinking tree support and product observations."""
from itertools import product
from fractions import Fraction
import numpy as np
from finite import close, eye, rng, su3, adj, spin_j, pfaffian

J = spin_j[:2,:2]
for rp,rm in ((2,2),(6,0),(0,6)):
    q = rp+rm
    # Four extra gapped coordinates. Pfaffian of the joint source
    # and field matrix reads the undivided coefficient including signs.
    A = np.zeros((q+4,q+4),complex)
    A[q:,q:] = np.kron(np.diag([.37,.81]),J)
    F = rng.normal(size=(q,q+4))+1j*rng.normal(size=(q,q+4))
    M = np.block([[np.zeros((q,q)),F],[-F.T,A]])
    expected = (-1)**(q//2)*np.linalg.det(F[:,:q])*.37*.81
    close(pfaffian(M),expected)
    for _ in range(10):
        D = rng.normal(size=(q,q))
        M[:q,:q] = D-D.T
        close(pfaffian(M),expected)
    if rp==rm:
        # Same chirality misses the opposite kernel.
        M[:q,rp+q:2*q]=0
        M[rp+q:2*q,:q]=0
        close(pfaffian(M),0)
for k in (1,3,9):
    card = sum(all(j==0 for j in p) for p in product(range(k),repeat=4))
    assert Fraction(card,k**4)==Fraction(1,k)**4
U=[su3(1.) for i in range(19)]
R=[adj(x) for x in U]
def path(a,b):
    w=eye(8)
    for t in R[a:b]:
        w=w@t
    return w
for i in range(19):
    for j in range(i,20):
        close(path(i,j)@path(j,19),path(i,19))
        close(path(i,19)@path(j,19).T,path(i,j))
print("OK | 3 singular strata with added skew contacts, shrinking ratios and 209 split octet paths")
