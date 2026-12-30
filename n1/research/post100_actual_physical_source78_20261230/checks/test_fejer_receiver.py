"""Finite check of the exact triangular Fourier cutoff and characteristic receiver."""
import numpy as np
from fractions import Fraction as Q
from random import Random
# On sufficiently fine roots of unity: exact degree <2B polynomial quadrature,
# and uniform integration of nonnegative kernel. Rounded only for numerical display.
for B in range(1,30):
    N=256*B;t=2*np.pi*np.arange(N)/N
    # F_{2B}(theta)=|sum_{j=0}^{2B-1} e^{ij theta}|²/(2B)
    f=abs(np.exp(1j*np.arange(2*B)[:,None]*t).sum(axis=0))**2/(2*B)
    assert np.max(abs(f.imag if np.iscomplexobj(f) else 0))==0
    assert abs(f.mean()-1)<1e-11
    for k in [-2*B,-B,-1,0,1,B,2*B]:
        coeff=(f*np.exp(1j*k*t)).mean()
        expected=max(0.,1-abs(k)/(2*B))
        assert abs(coeff-expected)<2e-11
# Exact finite integer probabilities show no factor B in the inequality.
rng=Random(78079)
for _ in range(1000):
    B=rng.randrange(1,6);ks=list(range(-3*B,3*B+1))
    a=[Q(rng.randrange(1,100)) for k in ks];b=[Q(rng.randrange(1,100)) for k in ks]
    a=[v/sum(a) for v in a];b=[v/sum(b) for v in b]
    f=[max(Q(0),Q(1)-Q(abs(k),2*B)) for k in ks]
    E0=sum(v*x for v,x in zip(a,f));EM=sum(v*x for v,x in zip(b,f))
    inner=sum(v for k,v in zip(ks,a) if abs(k)<=B)
    outer=sum(v for k,v in zip(ks,b) if abs(k)<=2*B)
    assert E0>=inner/2 and outer>=EM
    assert outer>=inner/2-abs(EM-E0)
print("PASS 29 finite Fejér Fourier profiles and 1,000 exact triangular probability checks.")
print("No actual equality of phase activities or fixed-probe tightness is tested.")
