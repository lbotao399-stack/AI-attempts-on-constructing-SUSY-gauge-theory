"""Finite tests for AP detection, octet rotations and incidence masks."""
from itertools import combinations, product
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from finite import adj, gamma, eye, close, col, su3, chir

# Momentum p is periodic and k and -p-k are antiperiodic.
basis = eye(4)
waves = []
for i, j in combinations(range(4), 2):
    p = 2*basis[i]
    B = np.outer(p, basis[j])-np.outer(basis[j], p)
    tensor = 2*gamma[i]@gamma[j]
    S = tensor@np.array(gamma)
    T = np.einsum('ij,jkl->ikl', B, gamma)
    for a in product([-1, 1], repeat=4):
        k = np.array(a)
        u, v = np.einsum('i,mijk->mjk', -p-k, [S, T])
        z = np.einsum('i,ijk->jk', p, T)
        waves.extend(np.array([u,v,-u,-v,z])[:, :2, 2:].reshape(5,-1).T)
mat = np.array(waves)
assert np.linalg.matrix_rank(mat)==3
close(mat@np.array([[1,0,1,0,0],[0,1,0,1,0]]).T, 0)
assert np.linalg.svd(mat[:,[0,1,4]],compute_uv=False)[-1] > 1

# A finite set kills one adjoint. Full continuous invariants in tensor
# degrees one to three are counted by the eight-generator Casimir.
z = np.exp(2j*np.pi/3)
A, B = np.diag([1,z,z*z]), np.roll(eye(3),1,axis=0)
power = np.linalg.matrix_power
close(sum(adj(power(A,i)@power(B,j)) for i,j in product(range(3),repeat=2)),0)
t = -1j*col
gens = np.array([2*np.einsum("aij,bji->ab",col,H@col-col@H).real for H in t])
for b,expected in [(1,0),(2,1),(3,2)]:
    gram = np.zeros((8**b,8**b))
    for h in gens:
        H = sum(np.kron(np.kron(eye(8**j),h),eye(8**(b-1-j))) for j in range(b))
        gram += H.T@H
    eig = np.linalg.eigvalsh(gram)
    assert np.sum(eig<1e-7)==expected and min(eig)>-1e-7
    if b==2:
        close(gram@eye(8).ravel(),0)
    if b==3:
        f = gens.ravel()
        d = np.array([2*np.einsum('aij,bji->ab',col,H@col+col@H).real for H in col]).ravel()
        for v in [f,d]:
            assert v@v > 1
            close(gram@v,0)
            v = v.reshape(8,8,8)
            r = adj(su3(.9))
            close(np.einsum('ia,jb,kc,abc->ijk',r,r,r,v),v)

def matchings(nodes):
    if not nodes:
        yield ()
        return
    a,*tail = nodes
    yield from matchings(tail)
    for b in tail:
        for m in matchings([x for x in tail if x!=b]):
            yield ((a,b),)+m

for n in range(1,9):
    nodes = list(range(n))
    def others(pi):
        return [v for v in nodes if all(v not in e for e in pi)]
    G = {i:F(1+i,n+1) for i in nodes}
    def multiply(values):
        s=F(1)
        for v in values:
            s*=v
        return s
    terms = defaultdict(F)
    for pi in matchings(nodes):
        left = others(pi)
        for sig in matchings(left):
            terms[tuple(sorted(pi+sig))]+=(-1)**len(sig)*multiply(G[v] for v in left)
    for pi in matchings(nodes):
        assert terms[pi]==multiply(1-G[i]*G[j] for i,j in pi)*multiply(G[k] for k in others(pi))
assert F(1,2)+2*F(25,34)-F(5,2)==-F(9,17)
assert F(7,4)*3>4 and F(4,3)-F(2,5)<1
print("AP detector rank 3 with two exact nulls, octet tensor ranks 0/1/2, masked clovers through 8 passed")
