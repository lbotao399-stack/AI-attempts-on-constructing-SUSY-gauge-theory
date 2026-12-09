#!/usr/bin/env python3
"""Finite signed cubical-chain and SU(2) coefficient checks. Not a mass-source bound."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

def qm(q,p):
 a,b,c,d=q;e,f,g,h=p
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(q):return (q[0],)+tuple(-v for v in q[1:])
nQ=0; quats=set()
for v in product(range(-2,3),repeat=3):
 s=sum(x*x for x in v)
 quats.add((Q(1-s,1+s),)+tuple(Q(2*x,1+s) for x in v))
quats.add((Q(-1),Q(0),Q(0),Q(0)))
for q in quats:
 assert sum(t*t for t in q)==1
 cols=[qm(q,qm(tuple(int(t==j+1) for t in range(4)),conj(q))) for j in range(3)]
 assert all(z[0]==0 for z in cols)
 tr=sum(z[j+1] for j,z in enumerate(cols))
 u2=4*sum(t*t for t in q[1:])
 assert tr-3== -u2
 assert sum((cols[j][k+1]-(j==k))**2 for j in range(3) for k in range(3))==2*u2
 nQ+=1
print('exact SU(2) adjoint trace and Hilbert-Schmidt identity:',nQ)

# Directed cubical chains in the ordinary unwrapped Z^4 chart. Root at origin,
# face (p,i,j) has lower corner p, i<j, and canonical sign order i then j.
O=(0,)*4
def step(x,i,t):return tuple(a+(k==i)*t for k,a in enumerate(x))
def chain(w):
 r=Counter(); x=O
 for i,t in w:
  y=step(x,i,t)
  r[(x if t>0 else y,i)]+=t;x=y
 return r,x
def canon(x):
 return [(i,1 if l>=0 else -1) for i,l in enumerate(x) for _ in range(abs(l))]
def clean(c):return {key:v for key,v in c.items() if v}
def bd(S):
 z=Counter()
 for (p,i,j),a in S.items():
  z[(p,i)]+=a;z[(step(p,i,1),j)]+=a;z[(step(p,j,1),i)]-=a;z[(p,j)]-=a
 return clean(z)
checks=0
for x in product(range(-2,3),repeat=4):
 for i in range(4):
  for s in (-1,1):
   y=step(x,i,s); old=canon(x); w=old+[(i,s)]
   T,_=chain(w); D,_=chain(canon(y));T.subtract(D)
   faces=Counter();count=0;axes=set()
   # Commute appended marked edge across each later coordinate run. Locate
   # each physical plaquette from the actual prefix before the transposition.
   for k in reversed(range(len(old))):
    j,t=w[k]
    if j<=i:break
    assert w[k+1]==(i,s)
    _,p=chain(w[:k]);p=step(p,i,min(s,0));p=step(p,j,min(t,0))
    faces[(p,i,j)]-=s*t
    w[k],w[k+1]=w[k+1],w[k]
    count+=1;axes.add(j)
   V,end=chain(w)
   assert clean(V)==clean(D) and end==y
   assert bd(faces)==clean(T)
   assert len(axes)<=3 and count==sum(abs(v) for v in x[i+1:])
   assert sum(abs(v) for v in faces.values())==count
   # Exact discrete Stokes on a colored signed link cochain, also checking the
   # treatment of zero fan / marked tree edge. No physics or sampling involved.
   def A(z,j):return (3+sum((a+1)*(t+1)**2 for a,t in enumerate(z)))*(j+1)+z[(j+1)%4]**3
   R=sum(n*(A(p,i)+A(step(p,i,1),j)-A(step(p,j,1),i)-A(p,j))
         for (p,i,j),n in faces.items())
   assert R==sum(n*A(p,j) for (p,j),n in T.items())
   checks+=1
print('exact oriented four-dimensional tree fan/area/Stokes checks:',checks)
for p in (Q(5,2),Q(11,4),Q(29,10),Q(3)):
 tail=Q(3,16)*(1-1/p)
 assert tail==Q(1,8)-Q(3,16)*(1/p-Q(1,3))
 assert Q(1,2)-2*Q(3,16)==Q(1,8)
 assert 1+Q(1,2)+Q(1,8)==Q(13,8)
