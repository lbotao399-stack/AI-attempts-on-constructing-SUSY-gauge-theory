#!/usr/bin/env python3
"""Odd longitudinal shell parameter H and its selected local R spin variation."""
from fractions import Fraction as F
from itertools import product
from math import comb,factorial
# raw H=-4s p^{k+1}/((k+2)k!), set s=1
hs={k:-F(4*(k+1),k+2) for k in range(3)}
assert hs=={0:F(-2),1:F(-8,3),2:F(-3)}
targets=[(3,(0,0)),(3,(0,1)),(2,(2,0))] # raw dotted index and n,m derivative counts
def eps(a,b,c):
 if len({a,b,c})!=3:return 0
 t=(a,b,c);return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
def sgn(C):return (-1)**sum(C[i]>C[j] for i in range(len(C)) for j in range(i+1,len(C)))
def degree(v):return v[1][0]+v[1][1]
def hder(j):
 spin,d=targets[j]
 return (d[0]+(spin==2),d[1]+(spin==3))
# use R=c111 c222 -3 c112 c122, all c with a '2' use X_-.
terms=[(F(1),(2,(2,0)),(3,(0,2))),(-F(3),(3,(2,0)),(3,(1,1)))]
out=F(0);ledger=[]
for coeff,l,r in terms:
 for which in [0,1]:
  var,spec=(l,r) if which==0 else (r,l)
  for c in range(3):
   if targets[c]!=spec:continue
   for a,b in product(range(3),repeat=2):
    if len({a,b,c})!=3:continue
    if targets[b][0]!=var[0]:continue
    hd=hder(a);bd=targets[b][1]
    if tuple(hd[i]+bd[i] for i in range(2))!=var[1]:continue
    mult=comb(var[1][0],hd[0])*comb(var[1][1],hd[1])
    # δX=−g/2 [H,X]; score in raw units sg.
    factor=coeff*(-1)**which*sgn([a,b,c] if which==0 else [c,a,b])*eps(c,a,b)*mult*hs[degree(targets[a])]*(-F(1,2))
    out+=factor;ledger.append((which,c,a,b,mult,factor))
print('H equal-axis Taylor derivatives in s units',hs)
print('contributions in raw sg units',ledger)
assert out==-F(10,3)
# R physical unit (4/rho²), output rho³/8, Qstar=-2s rho: multiply -1/(4s)
assert out*(-F(1,4))==F(5,6)
print('PASS longitudinal covariant spin endpoint variation of R: -10sg/3 raw, +5g/6 LLC, selected component only')
