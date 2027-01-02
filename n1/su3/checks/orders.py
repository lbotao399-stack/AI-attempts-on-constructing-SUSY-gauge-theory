"""Composition of two different smoothing indices on the true alias mesh."""
from itertools import product
import numpy as np
from finite import close


def box(q,n):
    q = q/(2*np.pi)
    return np.prod(np.sinc(n*q)/np.sinc(q),axis=-1)


def aliases(p,n):
    return (p+2*np.pi*np.array(list(product(range(-(n//2),n//2+1),repeat=4))))/n


def phi(q):
    v = np.sin(q)
    k = -1+(1-np.cos(q)).sum(axis=-1)
    s = (v*v).sum(axis=-1)
    w = np.sqrt(k*k+s)
    return v/np.where(k<0,s/(w-k),w+k)[...,None]


def check(p,j,k):
    q = aliases(p,9)
    A = box(3*q,3)**j*box(q,3)**k
    close(A,box(q,9)**j*box(q,3)**(k-j))
    direct = (A**2@phi(q))/9
    t = aliases(p,3)
    fine = (t[:,None,:]+2*np.pi*np.array(list(product(range(-1,2),repeat=4))))/3
    inner = ((box(fine,3)**(2*k))[...,None]*phi(fine)).sum(axis=1)/3
    close(direct,(box(t,3)**(2*j)@inner)/3)
    if k>j:
        assert np.linalg.norm(direct-box(q,9)**(2*j)@phi(q)/9)>1e-6


for j in (5,6,8,11):
    for k in (j,j+1):
        for p in (np.pi*np.array([1,3,-1,5])/8, np.array([.35,.26,-.17,.32])):
            check(p,j,k)
print("OK | 16 same- and changed-order alias sums, including mismatch control")
