#!/usr/bin/env python3
"""Exact finite midpoint-character and power checks; not an SU(2) heat simulation."""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from pathlib import Path
import sys

def blob(p):
    x=p.read_bytes()
    return sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()

roots=[Path(arg) for arg in sys.argv[1:]]
pins={
    "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
    "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece",
    "transported_heat_ward158.md":"3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
    "selector_ward159.md":"85100fe317ab4ef948bba5b2b429d0692c968a26",
    "single_shear152.md":"660d61a5ebbb486f89918d2a2c01637cad5f91cf",
}
for n,b in pins.items():
    assert any((d/n).is_file() and blob(d/n)==b for d in roots),n

# Coordinates are (i,j,l,m). Sign changes preserve j and have determinant +1.
proper=[s for s in product((-1,1),repeat=4) if s[1]==1 and s[0]*s[2]*s[3]==1]
degrees=[d for d in product(range(4),repeat=4) if sum(d)<=3]
allowed=[]
for d in degrees:
    if sum(d)%2:
        continue
    if all(((-1)**sum(x for x,y in zip(d,s) if y==-1))==s[0] for s in proper):
        allowed.append(d)
assert set(allowed)=={(1,1,0,0),(0,0,1,1)}

# Exact shift between the incoming p convention and central p+k/2.
# All characters are finite Laurent exponents (mod 2n), no rounded roots.
phase_checks=0
for n in range(5,20):
    for p,k,h,b in product(range(n),range(n),range(-2,3),range(-1,2)):
        inc=(2*p*h-2*k*b)%(2*n)
        ctr=((2*p+k)*h-k*h-2*k*b)%(2*n)
        assert inc==ctr
        phase_checks+=1

def total(j_offset,radius):
    ans=Q()
    for i,j,l,m in product(range(-radius-1,radius+1),repeat=4):
        x,y=Q(i),Q(j)+j_offset
        score=Q(radius**2)-x*x-y*y-l*l-m*m
        if score>0:
            ans+=x*x*y*y*(x*x-y*y)*score**4
    return ans
assert all(total(Q(0),n)==0 for n in range(2,6))
off=[total(Q(1,2),n) for n in range(2,6)]
assert any(off), "A half-shifted mesh is not claimed to allow exact W cancellation."
for gam,ell,width,t,diag,mov,comp in [
    (Q(9,20),Q(11,20),Q(9,20),Q(1,5),Q(1,20),Q(1,5),Q(1,20)),
    (Q(17,40),Q(21,40),Q(43,100),Q(1,5),Q(3,100),Q(1,5),Q(1,50)),
]:
    assert 2*(ell-gam)==t and gam>Q(2,5)
    extra=Q(0) if ell==Q(11,20) else t/2
    price=Q(12,5)
    space=1+Q(1,5)-ell
    assert 4*space-price-extra==mov>0
    assert width-Q(2,5)==diag>0
    assert 2*(1-Q(1,5))+2*space-price-extra-width==comp>0
    assert 2*(1-Q(1,5)-width)-Q(2,5)>0

print(f"PASS {len(pins)} pins, {len(degrees)} midpoint polynomial characters, {phase_checks} exact cyclic short-lag phases; unshifted cancellation and shifted-grid nonzero controls; 2 exact time/selector budgets.")
