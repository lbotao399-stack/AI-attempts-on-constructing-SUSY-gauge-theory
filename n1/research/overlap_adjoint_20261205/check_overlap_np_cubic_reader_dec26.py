"""Cubic-rest-group projection of the *bare*, archived K–S diagnostic.
Not the fitted S/T-renormalized physical supercurrent. No statistical inference.
"""
import itertools,math
from pathlib import Path
import numpy as np
import sympy as sp
from fractions import Fraction
from math import comb
# same donor Clifford frame and C inverse as actual pilot
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
I=np.eye(2); Z=np.zeros((2,2)); gamma=[np.block([[Z,-1j*s],[1j*s,Z]]) for s in pauli]+[np.block([[Z,I],[I,Z]])]
eps=np.array([[0,1],[-1,0]],complex)
Ci=np.block([[eps,Z],[Z,-eps]])
planes=list(itertools.combinations(range(4),2))
gp=[gamma[i]@gamma[j] for i,j in planes]
f=[(r@Ci)[:2,:2] for r in gp]
assert all(np.max(abs(r-r.T))<1e-15 for r in f)
t=[(g@Ci)[:2,2:] for g in gamma]
# For upper-chirality output, bare S uses minus input; t converts vector index.
S=np.zeros((2,2,2,24),complex) # a,b,d where t_{b d} S_a
Kraw=np.zeros_like(S)
for p,A in enumerate(gp):
    for a,b,c in itertools.product(range(2),repeat=3):
        Kraw[a,b,c,4*p+c]=f[p][a,b]
    for a,b,d in itertools.product(range(2),repeat=3):
        S[a,b,d,4*p:4*p+4]=sum(t[mu][b,d]*(A@gamma[mu])[a,:] for mu in range(4))
# symmetric three-index tensor components in orthonormal weight basis.
def sym_rows(R):
    rows=[]
    for k in range(4):
        words=[w for w in itertools.product(range(2),repeat=3) if sum(w)==k]
        rows.append(sum(R[w] for w in words)/math.sqrt(len(words)))
    return np.array(rows)
K=sym_rows(Kraw); J=sym_rows(S)
# All raw K rows charge + and J rows charge -; no anomalous gamma-trace contamination in sym projection.
assert np.max(abs(K[:,[4*p+a for p in range(6) for a in [2,3]]]))<1e-15
assert np.max(abs(J[:,[4*p+a for p in range(6) for a in [0,1]]]))<1e-15
E=np.array([[(1 if i%2==0 else -1) if i+j==3 else 0 for j in range(4)] for i in range(4)],complex)
# Exact finite-group statement. Sym^3 of SU2 π/2 rotations around 1 and 3.
# A monomial basis has rational/sqrt-free expansion through explicit tensor products;
# use unnormalized symmetric coefficients s_k = 1/binom(3,k) sum component.
Is=sp.I; sqrt=sp.sqrt
p1=sp.Matrix([[0,1],[1,0]]);p3=sp.diag(1,-1)
def sym3(u):
    words=[list(itertools.product(range(2),repeat=3)) for _ in range(4)]
    words=[[w for w in rows if sum(w)==k] for k,rows in enumerate(words)]
    return sp.Matrix(4,4,lambda i,j:sp.simplify(sum(sp.prod(u[a,b] for a,b in zip(words[i][0],w)) for w in words[j])))
Ux=sym3((sp.eye(2)-Is*p1)/sqrt(2)); Uz=sym3((sp.eye(2)-Is*p3)/sqrt(2))
# invariant pairing in unnormalized coefficient basis.
Es=sp.Matrix(4,4,lambda i,j: sp.Rational((-1)**i,comb(3,i)) if i+j==3 else 0)
assert (Ux*Es*Ux.T-Es).applyfunc(sp.simplify)==sp.zeros(4)
assert (Uz*Es*Uz.T-Es).applyfunc(sp.simplify)==sp.zeros(4)
# Commutant under these generating matrices has dimension one.
unknown=sp.symbols('x0:16');X=sp.Matrix(4,4,unknown)
M=sp.linear_eq_to_matrix(list(X*Ux-Ux*X)+list(X*Uz-Uz*X),unknown)[0]
assert M.rank()==15
print("PASS exact cubic spin-3/2 commutant rank 15 and invariant pairing.")
# Direct spin/plane covariance of the raw K and bare S rows on two spatial generators.
# R columns are defined by U sigma_i U† = sum_j sigma_j R_ji.
for axis in (0,2):
    U=(np.eye(2)-1j*pauli[axis])/math.sqrt(2)
    R=np.eye(4)
    for i,j in itertools.product(range(3),repeat=2):
        R[j,i]=np.trace(pauli[j]@U@pauli[i]@U.conj().T).real/2
    A=np.block([[U,Z],[Z,U]])
    W=np.array([[R[i,k]*R[j,l]-R[i,l]*R[j,k] for k,l in planes] for i,j in planes])
    P=np.kron(W,A)
    T=Ux if axis==0 else Uz
    N=np.diag([math.sqrt(comb(3,k)) for k in range(4)])
    M=N@np.array(T.evalf(),complex)@np.linalg.inv(N)
    assert np.max(abs(K@P-M@K))<1e-12
    assert np.max(abs(J@P-M@J))<1e-12
print("PASS direct K and bare S row intertwiners on cubic generators.")
print("K row norms:",np.linalg.norm(K,axis=1),"J row norms:",np.linalg.norm(J,axis=1))
# field-order matrices of centered source slots, weighted by the primary bridge.
for stem in ('2222','2226'):
    path=Path(__file__).resolve().parent/f'pilot_overlap_{stem}_v2.npz'
    if not path.exists():
        import os
        path=Path(os.environ.get('OVERLAP_NP_DATA_DIR','.'))/path.name
    with np.load(path,allow_pickle=False) as d:
        means=[]
        for c in ('chain0_','chain1_'):
            A=d[c+'all_sample_full'];w=d[c+'all_sample_weights'];R=np.einsum('ia,nab,jb->nij',K,A,J)
            inv=np.einsum('ij,nij->n',E.conj(),R)/4
            avg=np.einsum('n,nij->ij',w,R)/w.sum()
            v=np.dot(w,inv)/w.sum();means.append(v)
            resid=np.linalg.norm(avg-v*E)
            # No iid or MCMC uncertainty inference. Descriptive per-chain range and unprojected residual only.
            print(stem,c,"cubic-projected",v,"component span",float(np.max(abs(inv-v))),"non-invariant residual",resid)
        print(stem,"between chains difference",abs(means[0]-means[1]),"unvalidated bare diagnostic")
