"""Undivided cofactor and contact signs, including saturated pairs and repeated labels."""
import itertools
from collections import defaultdict
import numpy as np
from finite import close, rng

def pf(a):
    n=len(a)
    if n==0:
        return 1.
    return sum((-1)**(j+1)*a[0,j]*pf(a[np.ix_(idx,idx)])
               for j in range(1,n)
               for idx in [[l for l in range(1,n) if l!=j]])

a=.19
J=np.array([[0,1],[-1,0.]])
n=8
for null in [0,2,3,4]:
    s=np.array([0.]*null+[.37]*(4-null))
    q=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    form=q@np.kron(np.diag(s),J)@q.T
    for k in range(5):
        v=rng.normal(size=(2*k,n))
        def atoms(q):
            table=defaultdict(complex)
            for choice in itertools.combinations(range(4),k):
                remaining=np.prod([s[i] for i in range(4) if i not in choice])
                cols=[2*j+t for j in choice for t in (0,1)]
                table[tuple(s[list(choice)])]+=((-a)**k*np.linalg.det(q)*remaining
                                               *np.linalg.det(v@q.conj()[:,cols]))
            return table
        A=atoms(q)
        # Bordered form, action and left tags. No inverse even for nullity eight.
        skew=np.block([[np.zeros((2*k,2*k)),np.sqrt(a)*v],[-np.sqrt(a)*v.T,form]])
        # Explicit full Pfaffian by subset recursion with memoization.
        from functools import lru_cache
        @lru_cache(None)
        def expand(t):
            if not t: return 1
            return sum((-1)**(j+1)*skew[t[0],t[j]]*expand(t[1:j]+t[j+1:])
                       for j in range(1,len(t)))
        close(sum(A.values()),expand(tuple(range(len(skew)))),1e-8)
        u=np.zeros((4,4))
        for val in set(s):
            idx=np.nonzero(s==val)[0]
            u[np.ix_(idx,idx)]=np.linalg.qr(rng.normal(size=(len(idx),len(idx))))[0]
        q2=q@np.kron(u,np.eye(2))
        if null: q2[:,0]*=1j
        B=atoms(q2)
        for key in A: close(A[key],B[key],1e-8)
        if k<null: assert not any(A.values())
    for k in range(1,5):
        x=rng.normal(size=(k,k))
        mixed=np.block([[np.zeros_like(x),x],[-x.T,np.zeros_like(x)]])
        close(pf(mixed),(-1)**(k*(k-1)//2)*np.linalg.det(x))
print('OK | 20 list expansions through eight selected slots, including exact zeros and degeneracy')
