"""Free columns at different accumulated widths and both Gram tests."""
from itertools import product
import numpy as np
from finite import close, eye, chir, gamma

def theta(M,j):
    return (2/(M+1) if j == 1 else 1/M)


def aliases(p,L,j):
    l = np.array(list(product(range(-(L//2),L//2+1),repeat=4)))
    q = (p+2*np.pi*l)/L
    h = np.prod(np.sinc(L*q/(2*np.pi))/np.sinc(q/(2*np.pi)),axis=1)**j
    return q,h


def vector(p,M,j):
    q,h = aliases(p,M,j)
    s = np.sin(q)
    k = -1+np.sum(1-np.cos(q),axis=1)
    w = np.sqrt(k*k+np.sum(s*s,axis=1))
    d = w+k
    low = k<0
    d[low] = (s[low]**2).sum(axis=1)/(w[low]-k[low])
    return theta(M,j)*np.sum((h*h/d)[:,None]*s,axis=0)


def graph(p,M,j):
    return -1j*np.einsum("a,aij->ij",vector(p,M,j),gamma)[2:,:2]


def frames(p,M,j):
    if np.linalg.norm(p)==0:
        return eye(4)[:,2:],eye(4)[:,:2]
    B = graph(p,M,j)
    f = np.sqrt(1+np.linalg.norm(B)**2/2)
    return np.vstack([eye(2),B])/f,np.vstack([-B.conj().T,eye(2)])/f


def system(p,M,j):
    q,h = aliases(p,3,j)
    t = np.sqrt(theta(3*M,j)/theta(M,j))*h
    if j==1:
        t = t*np.exp(-1j*q.sum(axis=1))
    if np.linalg.norm(p):
        T = sum(abs(tt)**2*graph(qq,M,j) for tt,qq in zip(t,q))
        close(T,graph(p,3*M,j))
    A = np.zeros((164,164),complex)
    BG = np.vstack([np.kron(t[:,None],eye(4)[:2]),eye(4)[2:]])
    for i,(tt,qq) in enumerate(zip(t,q)):
        B,_ = frames(qq,M,j)
        A[2*i:2*i+2,2*i:2*i+2] = B[:2]
        A[-2:,2*i:2*i+2] = tt.conjugate()*B[2:]
    P,K = frames(p,3*M,j)
    A[:,-2:] = BG @ K
    Z = A @ A.conj().T
    W = A.conj().T @ A
    v = np.linalg.eigvalsh(Z)
    assert min(v)>1e-6
    close(v,np.linalg.eigvalsh(W))
    close(np.linalg.solve(A,BG @ P)[-2:],0)
    return np.min(v)

p0 = np.zeros(4)
p1 = np.pi*np.array([1,3,5,7])/8
p2 = np.array([.35,-.54,.13,.37])
for j in (1,4):
    for M in (1,3):
        for i in range(4):
            p = eye(4)[i]*1.e-6
            B,_ = frames(p,M,j)
            close(B @ B.conj().T,(eye(4)-chir)/2+
                  1j*chir @ gamma[i]*1.e-6/(2*M*theta(M,j)),1e-12)
        v = [system(p,M,j) for p in (p0,p1,p2)]
        print("j, M, min Gram",j,M,min(v))
# A target Gram alone can miss the extra occupied direction.
A = eye(4)[:2]
close(A @ A.T,eye(2))
assert np.linalg.matrix_rank(A.T @ A)==2
