"""CAR, arbitrary source coefficients, rectangular signs, and sixfold charge."""
from itertools import combinations
import numpy as np
from finite import close, eye, pfaffian, spin_j


def sets(n,k):
    return list(combinations(range(n),k))


def mask(I):
    return sum(2**i for i in I)


def car(n):
    a = np.zeros((n,2**n,2**n))
    for j in range(n):
        for k in range(2**n):
            if k & 2**j:
                a[j,k-2**j,k] = (-1)**((k%(2**j)).bit_count())
    J = np.kron(eye(n//2),spin_j[:2,:2])
    X = np.concatenate((np.einsum("ab,bji->aij",J[:n//2],a),a[n//2:]))
    Phi = np.zeros((2**n,2**n))
    Phi[0,2**(n//2)-1] = 1
    for k in range(1,2**n):
        j = k.bit_length()-1
        Phi[k] = Phi[k-2**j] @ X[j]
    close(Phi @ Phi.T,eye(2**n))
    return a,X,Phi


def wedge(B):
    n,k = B.shape
    v = np.zeros(2**n,dtype=B.dtype)
    for I in sets(n,k):
        v[mask(I)] = np.linalg.det(B[list(I)])
    return v


def signed_unshuffle(I):
    return (-1)**sum(i-k for k,i in enumerate(I))


def polynomial(M):
    n = len(M)
    Z = np.zeros(2**n)
    for k in range(0,n+1,2):
        for I in sets(n,k):
            R = sorted(set(range(n))-set(I))
            Z[mask(I)] = (-1)**(k//2)*signed_unshuffle(I)*pfaffian(M[np.ix_(R,R)])
    return Z


def contact(Z,C):
    # Multiply by exp(eta^T C^-1 eta/2) for adjacent quaternionic pairs.
    out = Z.copy()
    for j in range(0,len(C),2):
        for k in range(len(Z)):
            if not (k & (3<<j)):
                out[k+(3<<j)] -= C[j,j+1]*out[k]
    return out


a,X,Phi = car(8)
_,_,coarse = car(4)
C = np.kron(np.diag([-1,-1,1,1]),spin_j[:2,:2])
for c in [0.,.3,1.]:
    s = np.sqrt(1-c*c)
    R = np.kron(np.array([[c,0,-s,0],[0,.8,0,-.6],[s,0,c,0],[0,.6,0,.8]]),eye(2))
    for selection in range(16):
        indices = [i for i in range(8) if selection & 2**(i//2)]
        B = R[:,indices]
        psi = wedge(B)
        P = B @ B.T
        D = np.vstack((P[:4],(eye(8)-P)[4:]))
        Z = polynomial(C @ D)
        close(contact(Phi @ psi,C),Z)
        for m in [.01,.7]:
            # -X^T C m X/2 has commuting square-zero pair terms.
            v = psi.copy()
            for j in range(0,8,2):
                v -= m*C[j,j+1]*(X[j] @ (X[j+1] @ v))
            scaled = (Phi @ v)*[(1-m)**(k.bit_count()/2) for k in range(256)]
            close(contact(scaled,C), polynomial(C @ (m*eye(8)+(1-m)*D)))

# Every single-slot wedge, even when S is singular.
for s,t in [(.41,-.17),(0.,0.)]:
    S = np.kron(eye(2),np.hstack([s*eye(2),t*eye(2)]))
    ext = np.zeros((16,256))
    for j in range(5):
        for I in sets(8,j):
            for J in sets(4,j):
                ext[mask(J),mask(I)] = np.linalg.det(S[np.ix_(J,I)])
    comp = coarse.T @ ext @ Phi
    A = np.vstack([eye(8)[:4],S[2:]])
    G = np.vstack([S.T[:4],eye(4)[2:]])
    aug = np.zeros_like(comp)
    for j in range(5):
        for I in sets(8,j+2):
            for J in sets(4,j):
                K = sorted(set(range(4))-set(J))
                aug[mask(J),mask(I)] = signed_unshuffle(J)*np.linalg.det(np.hstack([A[:,I],G[:,K]]))
    close(aug,comp)

def filter6(k):
    return np.mean(np.exp(2j*np.pi*np.arange(6)*k/6))


for k in range(-16,17):
    close(filter6(k),int(k%6 == 0))
close(filter6(4+2),1)
close(filter6(4),0)
close(filter6(-4),0)
print("48 paired projections and 96 mass updates, all 256 rectangular wedge signs, Z6 OK")
