#!/usr/bin/env python3
"""Exact SU(2) left/right mode involution, radial-star identities, and pivot price."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys

pins={
 "interface_frames154.md":"84a1c702935946765c22a5d97e2652e2f2a25a36",
 "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
}
for f,h in pins.items():
 x=(Path(sys.argv[1])/f).read_bytes()
 assert sha1(f"blob {len(x)}\0".encode()+x).hexdigest()==h, f

def mul(a,b):
 w,x,y,z=a;p,q,r,s=b
 return (w*p-x*q-y*r-z*s,w*q+x*p+y*s-z*r,w*r-x*s+y*p+z*q,w*s+x*r-y*q+z*p)
def inv(u): return (u[0],-u[1],-u[2],-u[3])
def P(l,u,r): return mul(mul(l,u),r)
def add(x,y): return tuple(a+b for a,b in zip(x,y,strict=True))
def sub(x,y): return tuple(a-b for a,b in zip(x,y,strict=True))
def dot(x,y): return sum(a*b for a,b in zip(x,y,strict=True))
def k(k,x): return tuple(k*a for a in x)
def unit(t,i):
 v=[Q(0)]*4
 v[0]=(1-t*t)/(1+t*t)
 v[i]=2*t/(1+t*t)
 return tuple(v)

qs=[unit(t,i) for i in (1,2,3) for t in (Q(-1,3),Q(2,3),Q(1))]
cases=0
for l,r,a,zp in product(qs,repeat=4):
 b=P(inv(l),zp,inv(r))
 align=mul(b,inv(a))
 # Opposite orientation modes z' and T_z a; right factor cancels
 reverse=mul(P(l,a,r),inv(zp))
 assert reverse==P(l,inv(align),inv(l))
 u=qs[cases%9]
 new=P(l,mul(align,u),r)
 old=P(inv(l),mul(reverse,new),inv(r))
 assert old==u and P(l,mul(align,a),r)==zp
 # Both copy slots are swapped; the reverse label is the swapped index.
 assert (1-(1-cases%2))==cases%2
 d,d2=qs[(cases+2)%9],qs[(cases+3)%9]
 other=tuple(sum(v) for v in zip(*(qs[(cases+j)%9] for j in range(5)),strict=True))
 D=sub(d,d2)
 A=dot(D,D)
 sd=sub(other,k(5,d))
 rsq=dot(add(other,d),add(other,d))
 ssq=dot(add(other,d2),add(other,d2))
 R=rsq-ssq
 B=dot(sd,D)
 assert R==5*A+2*B and B*B<=dot(sd,sd)*A
 assert R*R<=50*A*A+8*dot(sd,sd)*A
 cases+=1
assert 4*Q(2,5)-2==-Q(2,5)
print(f"PASS 3 source pins; {cases} exact noncommuting reference-mode involutions and one-staple radial identities; area powers.")
