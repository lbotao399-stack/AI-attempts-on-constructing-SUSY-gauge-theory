#!/usr/bin/env python3
"""Independent exact finite checks for E14 R144 temporal folding/filtering.
Inputs must be original bytes at accepted R143/142/141 pins. No physical Wilson data."""
from fractions import Fraction as F
from hashlib import sha1
from math import comb
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
paths=[Path(sys.argv[1])] if len(sys.argv)>1 else [HERE,HERE.parent/"r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203"]
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pins={
"ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1",
"ward_slow142.md":"101030f9bf6adcc7dce9a929df64f8cbfd9ba11a",
"ward_locality_split142.md":"f50d2d14176a51ef8f130b0529c3809096e87ad4",
"ward_radial143.md":"19968dcd04c41c5cb153ebab174f652e394b979c",
"ward_radial_referee143.md":"75ba50f0e20a22a651872d483afbcfd98ff1ec3c",
}
for name,hh in pins.items():
    f=next((d/name for d in paths if (d/name).is_file()),None)
    assert f and blob(f.read_bytes())==hh,name
print("original source pins:",len(pins))

def k(q,l,n,j):
    return (1-q**l)**(2*j)*(q**l+q**(n-(2*j+1)*l))

# Literal native p_i/p_j thermal pair read with independent endpoint shifts u,v.
# Finite rational smear (-d..d), since d<l no wrap or zero-distance contacts.
nf=0
for j in (1,2,3,5):
    for l in (4,6,8):
        for n in ((2*j+2)*l,(2*j+3)*l,(2*j+7)*l):
            w=[F(1,3),F(2,3)]
            for q in (F(1,2),F(7,9),F(37,38),F(1)):
                d=sum(wi*wj*q**(u-v) for u,wi in enumerate(w) for v,wj in enumerate(w))
                raw=sum(wi*wj*sum((-1)**a *comb(2*j,a)*(q**((1+a)*l+v-u)+q**(n-(1+a)*l-v+u)) for a in range(2*j+1)) for u,wi in enumerate(w) for v,wj in enumerate(w))
                assert raw==d*k(q,l,n,j)
                assert d>=1 and d<=1/q and 0<=k(q,l,n,j)<=raw
                assert raw<=8*k(q,l//2,n,1)
                if q<1:assert raw>0
                if j>1 and q<1: assert k(q,l,n,j)!=(1-q**l)**(2*j)*(q**l+q**(n-3*l))
                nf+=1
print("literal AP two-arc native smeared finite differences:",nf)

# Lower witness inequality at x=l*h ~ log(4k), use only q^l = v rational.
# No float approximations to extremely small or large N.
low=0
for j in range(1,66):
    for den in (4*j,5*j, 8*j*j,16*j*j):
        v=F(1,den)
        assert F(1,16*j*j)<=v<=F(1,4*j)
        assert (1-v)**(2*j)>=F(1,2)
        assert v*(1-v)**(2*j)>=F(1,32*j*j)
        low+=1
print("high-order lower witness guards:",low)

# Signed Fourier stencil evaluated at exact rational points of S1 by Gaussian rationals,
# independent from Laplace pole q; oscillatory sign is not physical positivity.
def plus(z,v): return (z[0]+v[0],z[1]+v[1])
def mult(z,v): return (z[0]*v[0]-z[1]*v[1],z[0]*v[1]+z[1]*v[0])
def power(z,j):
    ans=(F(1),F(0))
    for _ in range(j):ans=mult(ans,z)
    return ans
nft=0;neg=pos=0
for r in [F(i,7) for i in range(12)]:
    z=((1-r*r)/(1+r*r),2*r/(1+r*r))
    for j in (1,2,3,4,7):
        for l in (1,2,5):
            u=power(z,l)
            coeff=mult(u,power((1-u[0],-u[1]),2*j))[0]
            assert coeff==sum((-1)**t*comb(2*j,t)*power(u,t+1)[0] for t in range(2*j+1))
            assert coeff**2<=((1-u[0])**2+u[1]**2)**(2*j)
            if r==0: assert coeff==0
            neg+=int(coeff<0);pos+=int(coeff>0);nft+=1
assert neg>0 and pos>0
print("signed temporal translation multiplier fixtures:",nft,"negative:",neg,"positive:",pos)

# Folded-kernel strong positivity must not be guessed for an ODD order.
# At the shortest noncoincident reverse arc the sign is negative rather than positive.
q=F(3,4);l=4;n=16
odd3=sum((-1)**a*comb(3,a)*(q**((1+a)*l)+q**(n-(1+a)*l)) for a in range(4))
assert odd3==(1-q**l)**3*(q**l-q**(n-4*l))<0
print("odd-order folding and low-spectrum sign confusions detected")
