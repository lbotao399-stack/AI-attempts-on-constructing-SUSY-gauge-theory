"""Finite exact guards for the uniform-last-axis argument, not finite-size evidence of a mass gap."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
rng=Random(430109)
def add(x,i,L):
 v=list(x);v[i]=(v[i]+1)%L;return tuple(v)
def edges(x,i,j,L):return frozenset(((x,i),(x,j),(add(x,i,L),j),(add(x,j,L),i)))
checks=last=nsq=geoms=0
for L in (4,5):
 by=defaultdict(list); rims=[]
 for x in product(range(L),repeat=4):
  for i,j in combinations(range(4),2):
   r=edges(x,i,j,L);assert len(r)==4
   for e in r: by[e].append(len(rims))
   rims.append(r)
 nsq+=len(rims); common=Counter()
 for ps in by.values():
  assert len(ps)==6
  for ij in combinations(ps,2): common[ij]+=1
 assert max(common.values())==1
 checks+=len(common)
 for run in range(6):
  order=list(range(len(rims)));rng.shuffle(order); red=[]; hit={}
  for p in order:
   if rims[p].isdisjoint(hit):
    for e in rims[p]:hit[e]=len(red)
    red.append(p)
  rs=set(red); degree=Counter()
  for g,r in enumerate(rims):
   if g not in rs and all(e in hit for e in r):
    four={hit[e] for e in r};assert len(four)==4
    degree[max(four)]+=1;last+=1
  assert degree and max(degree.values())<=20
  geoms+=1
# Multiplier to convert last-axis success/fail to the uniform inequality.
assert F(105,100)*F(303,100) < 10*2*F(99,100)**2*F(74,100)*F(1,4)
assert 400*F(1,1024)==F(25,64)<F(1,2)
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(p): return (p[0],-p[1],-p[2],-p[3])
def unit(t,j):
 v=[0,0,0];v[j]=2*t/(1+t*t);return ((1-t*t)/(1+t*t),*v)
nquo=0
for t in (F(1,56),F(1,112)):
 for i,j,k,invflag,paired in product(range(3),range(3),range(3),(False,True),(1,-1)):
  q=unit(F(2,5),i); v=unit(F(-1,3),j); b=unit(paired*t,k)
  # Real scalar of q b v in normal / opposite stored traversal equals the scalar
  # of b v q / b^-1 q^-1 v^-1 exactly. Haar spherical scalar is linear in axis.
  orig=mul(mul(q,b),v)
  if invflag: orig=inv(orig);W=mul(inv(q),inv(v));B=inv(b)
  else: W=mul(v,q);B=b
  assert orig[0] == B[0]*W[0]-sum(u*w for u,w in zip(B[1:],W[1:]))
  nquo+=1
print(f'PASS: {nsq} squares, {checks} intersecting pairs, {geoms} greedy rim rosters and {last} four-hit last-axis tests, {nquo} signed quaternion scalar controls')
