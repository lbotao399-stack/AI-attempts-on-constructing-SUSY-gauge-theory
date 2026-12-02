#!/usr/bin/env python3
"""Exact checks for the synthetic two-arc sign models, not a Wilson gauge integral."""
from fractions import Fraction as Q

d=Q(3,5)
def data(N,R,v,eps,base=True):
    # Each tuple: e^(-gap), amplitude^2 at R, forward spin, real mark X, E_c.
    hidden=[(1-Q(1,N),Q(1,10**3),sig,Q(1),(1+sig*eps*d)/2)
            for sig in (1,-1)]
    # Spin-balanced positive rank-one Gram decomposition with an independent
    # second direction (X=0 at that atom), like the analytical baseline.
    base_atoms=[]
    if base:
        for k,r in enumerate((Q(9,10),Q(7,8),Q(4,5),Q(2,3))):
            for sig in (1,-1):
                a=Q((k+1)**3,12)
                b=Q((k+1)**2,40*R**2)
                base_atoms.extend(((r,a,sig,Q(1),(1+b)/2),
                                   (r,a,sig,Q(0),Q(k+1,23*R**2))))
    c1,c2,d1,d2,t1,t2=[Q(0)]*6
    for rho,b,sig,x,y in (*hidden,*base_atoms):
        f=(1/rho-rho)/2
        w0=b*rho**(v-R)
        w1=b*rho**(N-v-R)
        wp,wm=w0+w1,w0-w1
        c1-=wm*sig*x*x
        c2+=wp*x*x
        d1-=wm*f*x*x
        d2+=wp*f*sig*x*x
        t1-=wm*f*x*y
        t2+=wp*f*sig*x*y
        assert wp>0
    return c1,c2,d1,d2,t1,t2,t1*d2-t2*d1,c1*t2-c2*t1

cases=0
for N in (36,48,72,108,144,192,384,768,1536):
    for R in (4,5,6,8):
        for v in (R,N//3,N//2,N-R):
            minus,zero,plus=[data(N,R,v,eps) for eps in (-1,0,1)]
            assert minus[:5]==zero[:5]==plus[:5]  # full current, scalar mixing
            assert minus[7]==zero[7]==plus[7]
            assert zero[6]==0 and minus[6]==-plus[6]
            assert zero[0]==zero[3]==0
            if v<N//2:
                assert plus[6]>0 and plus[7]>0
            elif v>N//2:
                assert plus[6]<0 and plus[7]<0
            else:
                assert plus[6]==plus[7]==0
            cases+=1
        for eps in (-1,0,1):
            z=data(N,R,N//3,eps,base=False)
            rho=1-Q(1,N)
            assert z[6]/z[7]==eps*d*(1/rho-rho)/2
            cases+=1
print(f"{cases} exact two-arc Fraction fixtures passed")
