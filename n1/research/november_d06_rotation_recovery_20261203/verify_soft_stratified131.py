"""Exact rational conditional-channel, label, and nonnested redraw checks."""
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from random import Random
from hashlib import sha1
from pathlib import Path
rng=Random(13142)
cnt=0
def check(x):
 global cnt
 assert x
 cnt+=1
def proj(p,f,key):
 mass=defaultdict(Q); num=defaultdict(Q)
 for i,v in p.items():
  mass[key(i)]+=v;num[key(i)]+=v*f[i]
 return {i:num[key(i)]/mass[key(i)] if mass[key(i)] else Q(0) for i in p}
def norm(p,f):return sum(p[i]*f[i]**2 for i in p)
def diff(f,g):return {i:f[i]-g[i] for i in f}
def normed(p):return {i:v/sum(p.values()) for i,v in p.items()}
def sqrtbound(a,b,c):
 return a+b<=c or (a+b-c)**2<=4*a*b
def tilt(p,f):
 return {i:p[i]*f[i]**2/norm(p,f) for i in p}
def joint(p,f,O):
 mass=defaultdict(Q)
 for i,v in p.items():mass[O(i)]+=v
 nu=tilt(p,f)
 return {(i,j):nu[i]*p[j]/mass[O(i)] if O(i)==O(j) and mass[O(i)] else Q(0)
         for i,j in product(p,p)}
def l1(p,q):return sum(abs(v-q[k]) for k,v in p.items())
# Exact actual strip-loop cochain labels: four disjoint components, independent
# comparison signs on the 3 disjoint spatial coordinate generators.
for centers in product(range(8),repeat=4):
 a,b,c,d=centers
 check((a^b,c^d)==((a^7)^(b^7),(c^7)^(d^7)))
# 8^4 possible 12 period bits, each of 64 strata has constant multiplicity.
hist=defaultdict(int)
for a,b,c,d in product(range(8),repeat=4):hist[a^b,c^d]+=1
check(len(hist)==64 and set(hist.values())=={64})
# Three missing cross-pair periods under global-flat action: 2^9 quotient states
# versus only 2^6 strip-relative labels. No joint orbit classification assumed.
check(len({(a^b,a^c,a^d) for a,b,c,d in product(range(8),repeat=4)})==512)
# Tiny parity symmetric positive full-support fixture, rare complete-face defects.
for _ in range(10):
 I=list(product((-1,1),(-1,1),(0,1),(0,1),(0,1),(0,1)))
 p=normed({i:Q(20+rng.randrange(9)) for i in I if i[0]==1})
 p={i:p[(1,i[0]*i[1],*i[2:])]/2 for i in I}
 x=lambda i:(i[0],i[2],i[4])
 y=lambda i:(i[1],i[3],i[5])
 A=lambda i:(i[0],i[2],i[3])
 C=lambda i:(i[1],i[2],i[3])
 H=lambda i:(y(i),i[2])
 z=lambda i:i[2:4]
 O=lambda i:(i[0]*i[1],i[2]^i[5],i[4])
 f={i:Q(i[0]*(1+2*i[2]+i[4])) for i in I}
 h=proj(p,f,H); fh=proj(p,f,A); gh=proj(p,f,C)
 check(proj(p,f,z)==dict.fromkeys(I,Q(0)))
 e=norm(p,f); eh=norm(p,fh)
 loss=norm(p,diff(f,h)); er=norm(p,diff(h,gh)); ei=norm(p,diff(f,fh))
 risk=norm(p,diff(f,gh)); lh=norm(p,diff(fh,proj(p,fh,C)))
 check(e-eh==ei)
 check(risk==loss+er)
 check(sqrtbound(lh,loss,2*(ei+er)))
 # actual same-law arbitrary nonnested O
 Lu=norm(p,diff(f,proj(p,f,O)))
 Lh=norm(p,diff(fh,proj(p,fh,O)))
 check(sqrtbound(Lu,Lh,ei))
 check(l1(joint(p,f,O),joint(p,fh,O))==l1(tilt(p,f),tilt(p,fh)))
 tv=l1(tilt(p,f),tilt(p,fh))
 check(tv**2<=16*ei/e)
 # Actual finite conditional product lower bound, choose conservative b
 for zz in product((0,1),repeat=2):
  pp=normed({i:v for i,v in p.items() if z(i)==zz})
  mx=defaultdict(Q);my=defaultdict(Q);mj=defaultdict(Q)
  for i,v in pp.items():mx[i[0]]+=v;my[i[1]]+=v;mj[i[:2]]+=v
  for a,c in product((-1,1),repeat=2):check(mj[a,c]>=Q(1,2)**6*mx[a]*my[c])
print('PASS',cnt,'exact checks')
