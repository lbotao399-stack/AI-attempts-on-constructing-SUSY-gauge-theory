"""Finite rational gate covariance and explicit periodic two-cube flux placement.
No Wilson-history attenuation statistic."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from hashlib import sha1
import sys
scope=Path(sys.argv[1])
pins={"pressure_rank152.md":"e3379c542eac7df2a4ca0b26ff87fb98b0435b38","replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601","center_quotient_covariant_transport.md":"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9","smeared_transmission_referee152.md":"ac46579771a295793188ec3d834a920f7d89fb13"}
for p,s in pins.items():
    b=(scope/p).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s
# Each direction of exact joint covariance has the same gate factor.
w=[F(1,10),F(2,10),F(3,10),F(4,10)]
x=[(1,5),(0,2),(-2,3),(5,-4)]
checks=0
for Qgs in product([F(0),F(1,2),F(1)],repeat=4):
    z=sum(a*b for a,b in zip(w,Qgs))
    if z==0: continue
    for v in product(range(-2,3),repeat=2):
        X=[sum(a*b for a,b in zip(p,v)) for p in x]
        m=sum(a*b for a,b in zip(w,X))
        mg=sum(a*b*c for a,b,c in zip(w,Qgs,X))/z
        var=sum(a*(b-m)**2 for a,b in zip(w,X))
        varg=sum(a*b*(c-mg)**2 for a,b,c in zip(w,Qgs,X))/z
        assert varg<=sum(a*b*(c-m)**2 for a,b,c in zip(w,Qgs,X))/z<=var/z
        checks+=1
# For two arbitrarily periodic short boxes, place ALL six flux tori outside both.
# Exercise translations including wrapping when either cube touches a raw seam.
N=18
def interval(c,r): return {(c+d)%N for d in range(-r,r+1)}
fixtures=[(0,0,0,0),(1,6,11,16),(17,16,15,14),(8,9,10,11),(0,9,1,10),(3,4,5,6)]
count=0
for a,b in product(fixtures,repeat=2):
  for ra,rb in [(1,1),(1,2),(2,3)]:
    A=[interval(c,ra+1) for c in a]
    B=[interval(c,rb+1) for c in b]
    for varying in combinations(range(4),2):
      fixed=[i for i in range(4) if i not in varying]
      outside={i:min(set(range(N))-A[i]-B[i]) for i in fixed}
      for u,v in product(range(N),repeat=2):
        p=[None]*4;p[varying[0]]=u;p[varying[1]]=v
        for i,c in outside.items(): p[i]=c
        assert not all(p[i] in A[i] for i in range(4))
        assert not all(p[i] in B[i] for i in range(4))
        count+=1
print(f"4 pins, {checks} exact normalized soft/hard gate quadratic forms, {count} flux-torus sites outside both enlarged periodic cubes")
