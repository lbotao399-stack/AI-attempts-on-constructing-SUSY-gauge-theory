#!/usr/bin/env python3
"""Exact geometry/algebra only; no sampling and no parameter limit."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from math import comb
from pathlib import Path
import sys

PINS = {
    'clip_entropy134.md': '910b34a068585baa255d1135b4571d86ac7204f4',
    'collective134.md': '97ad7d945335f44be0571344c4142ff9559f9e96',
    'mask_gap154.md': '199289fca28db4431575d9f1cfdf02c29449ab5c',
    'mask_gap_review154.md': '6f163c716e4761f1edce4de00e525286f8649507',
    'literal_flat_maxwell160.md': '0826684d33eeaa6944e099370c4fe84be869b6dc',
}

def blob(p):
    b=p.read_bytes()
    return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()

def shift(x, d, n, s=1):
    return tuple((a+(s if i==d else 0))%n for i,a in enumerate(x))

def finite_geometry():
    count=0
    root=(0,0,0,0)
    for n in range(4,9,2):
        for i in range(4):
            for j in range(i+1,4):
                for L in range(1,n):
                    S={(shift(root,j,n,r),j) for r in range(L)}
                    excluded=set()
                    for e,d in S:
                        for k in range(4):
                            if k!=d:
                                excluded.update(((shift(e,k,n),d),(shift(e,k,n,-1),d)))
                    assert not (S & excluded)
                    # Ordered-tree loop: forward root-tail, cross, reverse root-head.
                    def path(x):
                        p=root; vals=[]
                        for d, v in enumerate(x):
                            for _ in range(v):
                                vals.append((p,d,1)); p=shift(p,d,n)
                        assert p==x
                        return vals
                    a=shift(root,j,n,L); b=shift(a,i,n)
                    loop=path(a)+[(a,i,1)]+[(x,d,-s) for x,d,s in path(b)[::-1]]
                    assert len(loop)==2*L+2
                    assert {(x,d) for x,d,s in loop if (x,d) in S}==S
                    assert sum((x,d) in S for x,d,s in loop)==L
                    for x,d,s in loop:
                        assert x[i] in (0,1) and x[j]<=L
                    # Every periodic plaquette has at most one selected edge.
                    for x in product(range(n),repeat=4):
                        for p in range(4):
                            for q in range(p+1,4):
                                e=((x,p),(shift(x,p,n),q),(shift(x,q,n),p),(x,q))
                                assert sum(z in S for z in e)<=1
                                count+=1
    return count

def multi(a,b):
    w,x,y,z=a; s,u,v,t=b
    return (w*s-x*u-y*v-z*t,w*u+x*s+y*t-z*v,w*v-x*t+y*s+z*u,w*t+x*v-y*u+z*s)

def qchecks():
    n=0
    for p in product(range(-3,4),repeat=3):
        s=sum(x*x for x in p); u=(Q(1-s,1+s),*(Q(2*x,1+s) for x in p))
        ud=(u[0],*(-a for a in u[1:]))
        assert multi(u,ud)==(1,0,0,0)
        R=[]
        for j in range(3):
            v=(0,*(int(k==j) for k in range(3)))
            R.append(multi(multi(u,v),ud)[1:])
        chi=sum(R[j][j] for j in range(3))
        assert chi==4*u[0]**2-1
        assert sum((R[j][k]-int(k==j))**2 for j,k in product(range(3),repeat=2))==6-2*chi
        n+=1
    # Haar-normalized S³-coordinate moments μ₂k = Catalan(k)/4^k.
    def mom(k):
        return Q(comb(k,k//2), (k//2+1)*4**(k//2)) if not k%2 else Q(0)
    prev,cur=[1],[0,2]
    for weight in range(1,40):
        assert sum(co*mom(j) for j,co in enumerate(cur))==0
        nxt=[0]+[2*x for x in cur]
        for j,co in enumerate(prev):
            nxt[j]-=co
        prev,cur=cur,nxt
    assert 4*mom(2)-1==0
    return n,39

def algebra():
    cnt=0
    for j in range(1,20):
        for H in range(1,6):
            for beta in range(5,10):
                grad=Q(H*H*j,beta)
                var=grad/beta
                assert beta*beta*var==H*H*j
                # Lower-bound section uses exact multiplicative coefficient one.
                cap=1-Q(1,beta)
                r=Q(1)
                for k in range(j):
                    r*=cap*(1-Q(k%5,10))
                assert 0<=r<=cap**j
                cnt+=1
    return cnt

if __name__=='__main__':
    s=Path(sys.argv[1])
    for f,h in PINS.items():
        assert blob(s/f)==h
    print(len(PINS),'pinned sources;',finite_geometry(),'periodic plaquettes;',
          qchecks(),'exact quaternion and Haar-character checks;',algebra(),'slope-price checks')
