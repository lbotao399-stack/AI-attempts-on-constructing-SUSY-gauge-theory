"""Separated zero-spatial-momentum point-split S,T,chi matrix on cubic thermal tori."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from collections import Counter

import numpy as np

PLANES = tuple(combinations(range(4), 2))
MAGNETIC = tuple(p for p in PLANES if p[0] != 0)


def spin_trace(word):
    odd = set()
    sign = 1
    for i in word:
        sign *= (-1)**sum(j>i for j in odd)
        odd.symmetric_difference_update((i,))
    return 0 if odd else sign


@lru_cache(maxsize=1)
def trace_tensor():
    out = np.zeros((3, 2, 5, len(PLANES), len(MAGNETIC)), dtype=int)
    for i,p in enumerate(PLANES):
        choices = [(-1,p+(0,)), (1, (p[1],)) if p[0]==0 else (0, ()), (1,p)]
        for j,b in enumerate(MAGNETIC):
            for c,(sign,gs) in enumerate(choices):
                for proj,grow in enumerate(((),(0,))):
                    for n,gn in enumerate([()]+[(k,) for k in range(4)]):
                        out[c,proj,n,i,j] = -sign*spin_trace(grow+gs+gn+b)
    return out


def mult(coords, period):
    perms = 6 // prod(factorial(v) for v in Counter(coords).values())
    return perms * prod(1 if v==0 or 2*v==period else 2 for v in coords)


@lru_cache(maxsize=12)
def parts(period, t):
    qs=2*np.pi*np.arange(period)/period
    ks=qs+np.pi/period
    htime=2*np.sin(qs/2)
    ctime=np.cos(qs/2)
    py=np.exp(1j*t*qs)/period
    qt=np.stack([py, py*1j*np.sin(qs)])
    pt=np.exp(1j*t*ks)/period
    kt=np.stack([pt, pt*1j*np.sin(ks)])
    out=[]
    for coords in combinations_with_replacement(range(period//2+1),3):
        qq=qs[np.array(coords)]
        space=np.sin(qq)
        h=[htime]+list(2*np.sin(qq/2))
        c=[ctime]+list(np.cos(qq/2))
        norm=htime**2+sum(v*v for v in h[1:])
        if not any(coords): norm[0]=1
        P = np.zeros((len(PLANES),len(MAGNETIC),period))
        for i,(a,b) in enumerate(PLANES):
            for j,(u,v) in enumerate(MAGNETIC):
                z=(h[a]*h[u]*(b==v)-h[a]*h[v]*(b==u)-h[b]*h[u]*(a==v)+h[b]*h[v]*(a==u))
                P[i,j]=z*c[a]*c[b]*c[u]*c[v]/norm
                if not any(coords): P[i,j,0]=int((a,b)==(u,v))/3
        A = np.einsum('an,ijn->aij',qt,P)
        mat = np.einsum('crvij,aij->crva',trace_tensor(),A) * mult(coords,period)/period**3
        real=1-np.cos(ks)+sum(1-np.cos(qq))
        sine_sq=np.sin(ks)**2 + sum(space**2)
        sin_parts=np.array([-1j*np.sin(ks)]+[np.full(period,1j*s) for s in space])
        out.append((mat,real,sine_sq,sin_parts))
    return kt,out


def matrix(n,t,m):
    kt,table=parts(n,t)
    ans=np.zeros((3,2),dtype=complex)
    for mat,real,sine_sq,sports in table:
        G=np.vstack([real+m,sports])/((real+m)**2+sine_sq)
        ksum=np.einsum('an,vn->av',kt,G)
        for j in range(2):
            ans[j] += mat[j,:,:,0]@ksum[1] + mat[j,:,:,1]@ksum[0]
        ans[2]+=mat[2,:,:,0]@ksum[0]
    assert np.max(abs(ans.imag))<1e-10
    return ans.real.T


def fit(mat):
    return np.linalg.solve(mat[:,1:] * [1,-1],-mat[:,0])


if __name__=='__main__':
    for n in (5,6,7,8,9,10,12,16,20,24,28,32):
        t=(n-1)//2
        v=matrix(n,t,0)
        print(n,t,fit(v),np.linalg.det(v[:,1:]),flush=True)
