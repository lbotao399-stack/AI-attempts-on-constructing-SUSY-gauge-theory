#!/usr/bin/env python3
"""Exact canonical Fock factor and representation-sum controls."""
from itertools import combinations
from math import prod
from fractions import Fraction as Q
import json
import sympy as S

n=4
D=1<<n
def ang(j):
    a=S.zeros(D)
    for m in range(D):
        if m>>j&1:
            a[m^(1<<j),m]=(-1)**((m&((1<<j)-1)).bit_count())
    return a
c=[ang(j) for j in range(n)]
I=S.eye(D)
for j in range(n):
  for k in range(n):
     assert c[j]*c[k].T+c[k].T*c[j]==(I if j==k else S.zeros(D))

def gamma(b):
    R=S.zeros(D)
    inds={k:tuple(j for j in range(n)if k>>j&1) for k in range(D)}
    for i in range(D):
      for j in range(D):
        a,d=inds[i],inds[j]
        if len(a)==len(d):R[i,j]=b.extract(a,d).det() if a else 1
    return R

def ANN(a):
    return -sum((a[i,j]*c[i]*c[j]/2 for i in range(n) for j in range(n)),S.zeros(D))
def exp(a):
    assert a**3==S.zeros(D)
    return I+a+a**2/2
def major(a):
    q=a.copy()
    for k in range(q.rows):
        p=q[k,k]
        if not p>0:return False
        for i in range(k+1,q.rows):
            for j in range(k+1,q.cols):
                q[i,j]-=q[i,k]*q[k,j]/p
    return True

b=S.diag(2,3,4,5)
bh=b.copy();bh[1,2]=bh[2,1]=S.Rational(1,2)
aa=S.zeros(n);aa[0,1]=S.Rational(1,4);aa[1,0]=-aa[0,1]
aa[2,3]=S.Rational(1,3);aa[3,2]=-aa[2,3]
ab=aa.copy();ab[1,2]=S.Rational(1,2);ab[2,1]=-ab[1,2]
ra=ANN(aa);rb=ANN(ab)
p=b.det()*gamma(b.inv())
p2=bh.det()*gamma(bh.inv())
assert ra*rb==rb*ra
assert exp(rb)==exp(ra)*exp(rb-ra)
f=exp(ra)*p*exp(ra).T;g=exp(rb)*p2*exp(rb).T
assert major(f) and major(g)
assert major(8*f-g) and major(8*g-f)
assert (bh-b).rank()==2 and (ab-aa).rank()==2
# Normalized exterior factors preserve every occupancy contribution;
# for simultaneous diagonal b and b' only changed factors occur on empty modes.
ca=S.diag(3,4,5,6)
cb=S.diag(3,S.Rational(9,2),S.Rational(9,2),6)
X=ca.det()*gamma(ca.inv())
Y=cb.det()*gamma(cb.inv())
for m in range(D):assert Y[m,m]/X[m,m]==prod(cb[i,i]/ca[i,i]for i in range(n) if not (m>>i&1))
# Exact charge-indexed two-endpoint fixture: invariant multiplicity pairs
# V_j and its dual with the exterior representation at each endpoint.
lam=[Q(3,4),Q(3,8),Q(1,9)]
ext={0:[Q(3,4)],1:[Q(1,2),Q(1,3)],2:[Q(4,7),Q(3,4)]}
for t in [2,3,5]:
    blocks=[(j,a)for j,aa in ext.items()for a in aa]
    direct=sum((lam[j]*a)**t for j,a in blocks)
    split=sum(lam[j]**t*sum(a**t for a in aa)for j,aa in ext.items())
    assert direct==split>0
    for k in [0,1,2]:
      lhs=sum((1+Q(j*(j+2),4))**k*(lam[j]*a)**t for j,a in blocks)
      rhs=sum((1+Q(j*(j+2),4))**k*lam[j]**t*sum(a**t for a in aa)for j,aa in ext.items())
      assert lhs==rhs
print(json.dumps({"complete_Fock_states":D,"CAR_and_noncommuting_factors":True,
       "finite_Local_Loewner_controls":True,"charge_sector_moment_controls":9,
       "original_Wilson_sign_computed":False},sort_keys=True))
