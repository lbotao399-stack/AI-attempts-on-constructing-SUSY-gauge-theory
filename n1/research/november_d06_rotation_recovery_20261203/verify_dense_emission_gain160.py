#!/usr/bin/env python3
"""Finite exact checks for the diffusive dense emitted-site argument (not Wilson simulation)."""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from pathlib import Path
import sys

def blob(f):
    x=f.read_bytes()
    return sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
pins={
    "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
    "dense_band155.md":"cd8ef5f8d6d56e4bbf554d1a854f0a78a964e82d",
    "diffusive_review155.md":"55a17445d128d9d81ed4b8add915a7e06d68c522",
    "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece",
    "transported_heat_ward158.md":"3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
    "selector_ward159.md":"85100fe317ab4ef948bba5b2b429d0692c968a26",
    "affine_e14_score159.md":"462b4711270059d7808c88b347427b1d3e8f439e",
    "scalar_heat_jets159.md":"b9bbf28ee297c959e37452e71c1ce3c56720d662",
}
roots=[Path(x) for x in sys.argv[1:]]
for name,sha in pins.items():
    assert any((d/name).is_file() and blob(d/name)==sha for d in roots),(name,sha)

# Finite chain comparator. A normalized point flip score is a weighted flux
# difference, so the derivative of a genuinely distant product is zero.
n=12
states=range(1<<n)
S=tuple(range(n))
def var(x,i):
    return 2*((x>>i)&1)-1
base=[2**sum(var(x,i)==var(x,i+1) for i in range(n-1))
      *3**sum(var(x,i)==var(x,i+2) for i in range(n-2)) for x in states]
Z=sum(base)
def pf(weights,vals,mask):
    keys=[x & ~mask for x in states]
    nn,dd={},{}
    for x,k in enumerate(keys):
        nn[k]=nn.get(k,0)+weights[x]*vals[x]
        dd[k]=dd.get(k,0)+weights[x]
    return [Q(nn[k],dd[k]) for k in keys]
def jparent(weights,vals,parity):
    masks=[sum(1<<i for i in S if i%6==parity+2*j) for j in range(3)]
    chunks=[pf(weights,vals,m) for m in masks]
    return [sum(c[x] for c in chunks)/3 for x in states]
def bar(weights,vals):
    a=jparent(weights,jparent(weights,vals,0),0)
    b=jparent(weights,jparent(weights,vals,1),1)
    return [(u+v)/2 for u,v in zip(a,b)]
def local_read(weights,f):
    bf=bar(weights,f)
    b2=bar(weights,bf)
    # A real polynomial Q with Q(1)=1; the example needs only exact identities.
    return [3*(v-u) for v,u in zip(b2,bf)]  # (Q-I) f
f=[Q(var(x,0)+var(x,0)*var(x,1),2) for x in states]
g=[Q(var(x,1)) for x in states]
gf=[Q(var(x,n-1)) for x in states]
const=[Q(1) for _ in states]
old=local_read(base,f)
assert any(old)
mid=[g[x]*old[x] for x in states]
for z in (10,11):
    flipped=[base[x^(1<<z)] for x in states]
    delta=[u-v for u,v in zip(flipped,base)]
    assert sum(delta)==0
    assert all(mid[x^(1<<z)]==mid[x] for x in states)
    assert sum(t*v for t,v in zip(delta,mid))==0
    assert sum(t*v for t,v in zip(base,old))==0
    assert sum(t*v for t,v in zip(base,(a*b for a,b in zip(gf,old))))==0
    for s in (Q(-1,2500),Q(1,2000)):
        # Scale all weights by the same denominator; P projections ignore it.
        tilt=[s.denominator*v+s.numerator*u for u,v in zip(delta,base)]
        assert min(tilt)>0
        assert local_read(tilt,f)==old
        f_center=[u-Q(sum(v*w for v,w in zip(f,tilt)),sum(tilt)) for u in f]
        assert local_read(tilt,f_center)==old
        assert not any(local_read(tilt,const))
# A near point score does change the local kernels in this finite fixture.
z=1
tilt=[2000*base[x]+base[x^(1<<z)]-base[x] for x in states]
assert local_read(tilt,f)!=old

# Doubling k's period is a book-keeping necessity on the midpoint chart.
phase=0
for N in (8,12,18,22):
    for p,k,h,d in product(range(N),range(2*N),range(-3,4),range(-3,4)):
        direct=(2*p*h+2*k*d)%(2*N)
        centered=((2*p+k)*h+k*(2*d-h))%(2*N)
        assert direct==centered
        assert direct==(2*p*h+2*(k+N)*d)%(2*N)
        phase+=1

weights=[Q(-11,6),Q(3),Q(-3,2),Q(1,3)]
assert [sum(weights[j]*j**m for j in range(4)) for m in range(4)]==[0,1,0,0]
tau,ell=Q(41,30),Q(7,10)
assert ell>tau/2
assert Q(22,5)-5*ell-tau/2==Q(13,60)
assert Q(18,5)-3*ell-tau/2==Q(49,60)
assert Q(49,60)-Q(11,20)==Q(4,15)
assert Q(547,32)-4-tau/2>12
assert 12-8-Q(6,5)==Q(14,5)
print(f"PASS {len(pins)} pins, two remote-source finite conditional/weighted-flux fixtures at two real tilts, "
      f"one near-source control, {phase} exact doubled-period phases, 4 interpolation moments and 5 prices")
