"""Dual exact-rational radius checks for static compact W2 plus ordered marks."""
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from math import factorial
from functools import cache

p=np.load(Path(__file__).with_name('weighted_W2_identity_certificate.npz'))
A=np.asarray(p['A'], dtype=np.int64)
S=int(p['scale'])
H=np.array([27*sum(x!=1 for x in np.unravel_index(k,(3,)*4)) for k in range(81)])
D=F(19577,100000) # strictly below 4(1-cos(pi/10))
C=F(683,100) # chosen uniform envelope for 4+sqrt(8)+16*eta in grid search
K=F(31,100) # uniform bound on scalar Dirichlet inverse diagonal
ETA_MAX=F(12,10**6)
assert (C-4-16*ETA_MAX)**2>8 and C-4-16*ETA_MAX>0

@cache
def diagonal_certificate(steps=16):
    assert (8*(1-D/4)**2-5)**2>5 and 8*(1-D/4)**2-5>0
    rad=F(952,1000)
    assert rad>1-D/4
    k=steps
    def ret(k):
        n=factorial(2*k)
        return F(sum(n//(factorial(a)*factorial(b)*factorial(c)*factorial(k-a-b-c))**2
                 for a in range(k+1) for b in range(k-a+1) for c in range(k-a-b+1)),8**(2*k))
    hi=(sum(ret(j) for j in range(k+1))+ret(k)*rad**2/(1-rad**2))/4
    assert hi<K
    return hi

def correction(delta,m):
    g=12*delta
    assert 0<=g<=ETA_MAX
    # The compact inverse gap is D in both static frames. The collar
    # gauge makes the static boundary hops *identical* to the free ones.
    eps=K*C*g/D
    if m:
        dm=8*m+(1+m)**8-1
        assert dm<D
        # Difference at the compact field, not measured from free field.
        # The power-degree majorant at half of each of two radii is 3.
        eps+=3*(m*K+(1+m)*K*dm/(D-dm))
    return eps

def weight_for(q):
    B=A.astype(float)/S
    # q bounds the desired spectral radius. These floating solves only
    # propose positive integer weights; no floating arithmetic proves it.
    def integer(v):
        w=[int(round(x*10**10)) for x in v]
        assert min(w)>0
        return w
    return integer(np.linalg.solve(q*np.eye(81)-B,H+0.0001)), integer(np.linalg.solve(q*np.eye(81)-B.T,np.ones(81)))

def bound(eps,V,W):
    qr=max(F(sum(int(a)*w for a,w in zip(row,W)),S*wi)+eps*int(h)*sum(W)/wi for row,wi,h in zip(A,W,H))
    hl=sum(int(h)*v for h,v in zip(H,V))
    ql=max(F(sum(int(a)*v for a,v in zip(row,V)),S*vi)+eps*hl/vi for row,vi in zip(A.T,V))
    return qr,ql

def main():
    print('uniform scalar inverse diagonal bound:', float(diagonal_certificate()))
    for target in (F(9,10),F(95,100),F(99,100),F(999,1000)):
        W,V=weight_for(float(target))
        # Roots lie on a rational grid, exactly checked at both sides.
        for m in (F(0),F(1,10**9),F(2,10**9)):
            den=10**13
            lo,hi=0,10000000
            def ratio(k): return bound(correction(F(k,den),m),V,W)
            assert max(ratio(lo))<target and max(ratio(hi))>target
            while lo+1<hi:
                mid=(lo+hi)//2
                if max(ratio(mid))<=target: lo=mid
                else: hi=mid
            qr,ql=ratio(lo)
            assert max(qr,ql)<=target<max(ratio(lo+1))
            print(f'upper q={float(target):.3f} mark={float(m):.2e} curvature={float(F(lo,den)):.10e} '
                  f'bound_R={float(qr):.9f} bound_L={float(ql):.9f} verified_grid={lo}/{den}')

if __name__=='__main__':main()
