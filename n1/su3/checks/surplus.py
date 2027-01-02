"""AP flux diagnostic outside the collar, sparse test and triangular compression."""
from itertools import product
from collections import Counter
import numpy as np
from finite import eye, close, gamma, chir, rng


def magnetic(k):
    # At side 6 and charge ±3 the two magnetic shifts have scalar
    # twelfth powers 1. Clock and shift occur with multiplicity 3.
    n = 6
    P, Q = [np.zeros((36,36),complex) for j in range(2)]
    for x,y in product(range(n),repeat=2):
        sign = 1-2*(x==n-1)
        P[n*x+y,n*((x+1)%n)+y] = sign*np.exp(-2j*np.pi*k*y/n*(x==n-1))
        Q[n*x+y,n*x+(y+1)%n] = (1-2*(y==n-1))*np.exp(2j*np.pi*k*x/n**2)
    w = np.exp(2j*np.pi*k/36)
    close(P@Q,w*Q@P)
    for T in [P,Q]:
        close(np.linalg.matrix_power(T,12),eye(36))
    P,Q = np.roll(eye(12),-1,axis=0),np.diag(w**np.arange(12))
    T = [np.kron(P,eye(12)),np.kron(Q,eye(12)),np.kron(eye(12),P),np.kron(eye(12),Q)]
    X = 3*eye(576)-sum(np.kron(eye(4)-g,t)+np.kron(eye(4)+g,t.conj().T)
                        for g,t in zip(gamma,T))/2
    H = np.kron(chir,eye(144))@X
    close(H,H.conj().T)
    e = np.linalg.eigvalsh(H)
    assert min(abs(e))>.49
    return -9*int(sum(np.sign(e)))//2


def triangular(r):
    d = 80
    z = rng.normal(size=(d,r))+1j*rng.normal(size=(d,r))
    W = np.linalg.qr(z)[0]
    O = eye(d)[:,:10]
    R = eye(d)[:,10:-10]
    Z = W@np.linalg.svd(O.T@W,full_matrices=True)[2].conj().T[:,10:]
    F = np.column_stack([O,np.linalg.qr(R@R.T@Z)[0]])
    B = np.linalg.inv(F.conj().T@W)
    D = W@B@F.conj().T@(eye(d)-W@W.conj().T)
    T = eye(d)-D
    close(T@W,W)
    close(T@(eye(d)+D),eye(d))
    close(F.conj().T@T,(F.conj().T@W)@W.conj().T)


if __name__ == "__main__":
    a = (1,1,-2)
    weights = Counter(x-y for x in a for y in a)
    weights[0] -= 1
    assert weights=={0:4,3:2,-3:2}
    assert 2*magnetic(3)+2*magnetic(-3)==-36
    # Each factor is the choice of complete lines of either chirality.
    p = np.convolve(np.ones(9,dtype=int),np.ones(9,dtype=int))
    for b in range(1,4):
        q = np.polynomial.polynomial.polypow(p,b)
        assert (len(q)>8*b+18)==(b==3)
    for r in [12,32,64,68]:
        triangular(r)
    print("OK | side 6 AP octet index -36 (outside collar), 3-root threshold, 4 triangular inverses")
