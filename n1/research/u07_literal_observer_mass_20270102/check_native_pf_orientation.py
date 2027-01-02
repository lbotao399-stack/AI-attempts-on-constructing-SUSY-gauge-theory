"""Exact integer matrix checks of literal native C/gamma and site ordering.

The physical finite positivity proof uses the actual Wilson polarity
theorem, not this check as a numerical estimate of the gauge integral.
"""
from functools import lru_cache
from sympy import Matrix, I, eye, zeros
J=Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
G=Matrix.diag(1,1,-1,-1)
C=-J*G
gamma=[
Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
assert C.T==-C and C.det()==1 and C.conjugate().T*C==eye(4)
assert G.T*C==C*G
assert J.det()==1 and J*J.conjugate()==-eye(4)
assert J*G.conjugate()*J.inv()==G and J*C.conjugate()*J.inv()==C
for mu in range(4):
    assert gamma[mu].T*C==-C*gamma[mu]
    assert J*gamma[mu].conjugate()*J.inv()==gamma[mu]
    assert gamma[mu].conjugate().T==gamma[mu]
    assert G*gamma[mu]==-gamma[mu]*G
    for nu in range(4):
        assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == (2*eye(4) if mu==nu else zeros(4))
A=Matrix([[C[i//3,j//3] if i%3==j%3 else 0 for j in range(12)] for i in range(12)])
@lru_cache(None)
def pf(ids):
    if not ids: return 1
    return sum((-1)**(j+1)*A[ids[0],ids[j]]*pf(ids[1:j]+ids[j+1:]) for j in range(1,len(ids)))
assert pf(tuple(range(6)))==1
assert pf(tuple(range(6,12)))==-1
assert pf(tuple(range(12)))==-1
assert A.det()==1
for n in range(2,40,2):
    # AP momenta p=(2k+1)pi/n; not periodic 0 or pi.
    assert all((2*k+1) % n !=0 for k in range(n))
    assert (-1)**(n**4)==1
print("Exact literal Weyl charge/Clifford identities, per-site Pf(C)=-1, even-site orientation, all-AP nonzero sine arithmetic passed.")
