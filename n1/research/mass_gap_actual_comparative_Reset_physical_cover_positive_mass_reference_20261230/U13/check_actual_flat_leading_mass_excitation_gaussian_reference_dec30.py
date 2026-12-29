#!/usr/bin/env python3
"""Exact rational Fock verification of the actual four-mode Tree quadratic reference."""
from fractions import Fraction as Q
from itertools import combinations
from functools import reduce

def add(v,w):
    z=dict(v)
    for k,x in w.items(): z[k]=z.get(k,Q(0))+x
    return {k:x for k,x in z.items() if x}
def scale(v,c): return {k:x*c for k,x in v.items() if x*c}
def car(i,creation,v):
    out={}
    for mask,x in v.items():
        if bool(mask&(1<<i)) == creation: continue
        k=mask^(1<<i)
        out[k]=x*(-1)**((mask&((1<<i)-1)).bit_count())
    return out
def create(vector,v):
    return reduce(add,(scale(car(i,True,v),x) for i,x in enumerate(vector)),{})
def remove(vector,v):
    return reduce(add,(scale(car(i,False,v),x) for i,x in enumerate(vector)),{})
def X(i,v):
    if i==0: return car(1,True,v)
    if i==1: return scale(car(0,True,v),-1)
    return car(i,False,v)
def pf(A):
    if not A:return Q(1)
    return sum((-1)**(j+1)*A[0][j]*pf([[A[a][b] for b in range(len(A)) if b not in (0,j)] for a in range(len(A)) if a not in (0,j)]) for j in range(1,len(A)))
checks=0
for c,s in [(Q(0),Q(1)),(Q(1),Q(0))]+[((1-r*r)/(1+r*r),2*r/(1+r*r)) for r in map(Q,['1/5','1/3','1/2','2/3','4/5'])]:
  assert c*c+s*s==1
  u1=(c,Q(0),s,Q(0));u2=(Q(0),c,Q(0),s)
  v1=(-s,Q(0),c,Q(0));v2=(Q(0),-s,Q(0),c)
  vac={0:Q(1)}; psi=create(u1,create(u2,vac));emp=create(v1,create(v2,vac))
  def hole(v):return scale(remove(u1,remove(u2,v)),-1)
  def particle(v):return create(v1,create(v2,v))
  assert hole(psi)==vac and particle(psi)=={15:Q(1)} and particle(hole(psi))==emp
  checks+=3
  for b in map(Q,['1/100','1/10','1/3','1/2','3/4','1']):
    state=add(add(psi,scale(add(hole(psi),particle(psi)),b)),scale(particle(hole(psi)),b*b))
    p=c*c+b*b*s*s; q=s*s+b*b*c*c; u=c*s*(1-b*b)
    A=[[Q(0),b,Q(0),u],[-b,Q(0),-u,Q(0)],[Q(0),u,Q(0),-b],[-u,Q(0),b,Q(0)]]
    for k in range(5):
      for I in combinations(range(4),k):
        w=state
        for i in reversed(I): w=X(i,w)
        got=w.get(3,Q(0))
        want=Q(0) if k%2 else p*pf([[A[i][j]/p for j in I] for i in I])
        assert got==want,(c,s,b,I,got,want)
        checks+=1
    assert b*b+u*u==p*q
    assert q<=1 and p>=b*b
    assert ((p+b)**2+u*u)==p*(1+b)**2
    checks+=3
print(f'{checks} exact rational Fock, Wick, positive gap and scalar checks passed')
