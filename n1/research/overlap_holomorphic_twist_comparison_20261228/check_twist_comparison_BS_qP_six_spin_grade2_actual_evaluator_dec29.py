#!/usr/bin/env python3
"""Exact identities for six ordered spin slots through grade two; no physical fit."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
rng=Random(212)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,c):return tuple(c*x for x in a)
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
zero=(F(0),)*3; one=(F(1),F(0),F(0))
def pf(K,idx):
 if not idx:return one
 v=zero
 for j in range(1,len(idx)):
  v=add(v,sc(mul(K[idx[0]][idx[j]],pf(K,idx[1:j]+idx[j+1:])),(-1)**(j+1)))
 return v
def pairs(ids):
 if not ids:
  yield 1,();return
 for j in range(1,len(ids)):
  for sign,rest in pairs(ids[1:j]+ids[j+1:]):
   yield sign*(-1)**(j+1),((ids[0],ids[j]),)+rest
match=list(pairs(tuple(range(6))));assert len(match)==15
def gradepf(K):
 Z=[F(0)]*3
 for sign,ps in match:
  vals=[K[i][j] for i,j in ps]
  v=lambda i,k:vals[i][k]
  Z[0]+=sign*v(0,0)*v(1,0)*v(2,0)
  for i in range(3):
   a,b=[j for j in range(3) if j!=i]
   Z[1]+=sign*v(i,1)*v(a,0)*v(b,0)
   Z[2]+=sign*(v(i,2)*v(a,0)*v(b,0)+v(i,0)*v(a,1)*v(b,1))
 return tuple(Z)
def rand():return tuple(F(rng.randint(-9,9),rng.randint(1,7)) for _ in range(3))
for _ in range(100):
 K=[[zero]*6 for _ in range(6)]
 for i,j in combinations(range(6),2):
  K[i][j]=rand();K[j][i]=sc(K[i][j],-1)
 Z=pf(K,tuple(range(6)));assert Z==gradepf(K)
 A=rand();Fpoly=mul(A,Z)
 # elementary same denominator algebra with independent coefficients
 D=(F(1),*rand()[1:])
 y=(Fpoly[0], Fpoly[1]-D[1]*Fpoly[0], Fpoly[2]-D[1]*Fpoly[1]+(D[1]**2-D[2])*Fpoly[0])
 assert mul(D,y)==Fpoly
print('PASS 100 exact six-slot grade2 Pfaffian and same-denominator coefficient tests; no numerical physical input')
