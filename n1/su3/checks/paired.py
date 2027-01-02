"""Two AP cuts, exact 8-mode Fock matrix example and SU(3) face Gram."""
from itertools import combinations, product
import numpy as np
from finite import spin_j, chir, gamma, close, eye, su3

g = gamma[3].real
C = -spin_j @ chir
S = C @ g
R = g @ chir
close(R.T,-R)
close(S,spin_j @ R)
close(S.T @ C @ S,-C)
for eps in [-1,1]:
    v = (eye(4)+eps*g)/2
    close(-R @ v @ v.T,eps*chir@v)
    close(np.kron(-R,eye(8)) @ np.kron(v,eye(8)),np.kron(eps*chir@v,eye(8)))

links = np.array([su3(1.2) for _ in range(12)])
flat = links.reshape(-1,9)
features = np.hstack((flat,flat.conj()))/np.sqrt(6)
gram = features.conj() @ features.T
close(gram,(flat.conj() @ flat.T).real/3)
assert np.linalg.eigvalsh(np.exp(2.7*gram)).min()>0

# One spin copy, two sites, a sum of the two types of crossing
# generator. Bulk gamma_5 compression is traceless. Site order is -,+.
n=8
a = np.zeros((n,256,256))
for j,k in product(range(n),range(256)):
    if k & (1<<j):
        a[j,k-(1<<j),k] = (-1)**((k%(1<<j)).bit_count())
ad = a.transpose(0,2,1)
X = np.array([ad[1],-ad[0],a[2],a[3],ad[5],-ad[4],a[6],a[7]])
omega = eye(256)[0b00110011]
pair = eye(256)[0]
for i in range(0,n,2):
    pair += ad[i] @ (ad[i+1] @ pair)
B = sum(X[i]@X[i+1]-X[i+2]@X[i+3] for i in [0,4])
words = [v for k in range(5) for v in combinations(range(4),k)]
for left,right in [(1.,0.),(0.,1.),(.7,1.3)]:
    cut = -left*chir@(eye(4)-g)/2 + right*chir@(eye(4)+g)/2
    H = np.block([[.4*chir,cut],[cut.T,.4*chir]])
    gen = sum(H[j,k]*(ad[j]@a[k]) for j,k in zip(*np.nonzero(H)))
    e,U = np.linalg.eigh(gen)
    v0 = U @ (np.exp(.6*e)*(U.T@pair))
    for mass in [-.3,0.,.4]:
        v = term = v0.copy()
        for j in range(1,5):
            term = (mass/j)*(B@term)
            v = v+term
        bra,ket = [],[]
        for ids in words:
            b = omega.astype(complex)
            a1 = v.astype(complex)
            for j in reversed(ids):
                b = 1j*b @ np.einsum("r,rmn->mn",S[j],X[:4])
                a1 = 1j*X[4+j] @ a1
            bra.append(b)
            ket.append(a1)
        M = np.array(bra) @ np.array(ket).T
        close(M,M.conj().T)
        assert np.linalg.eigvalsh(M).min()>=-1e-10
print("both AP boundary channels, 9 full parity Gram tests and real SU(3) feature kernel OK")
