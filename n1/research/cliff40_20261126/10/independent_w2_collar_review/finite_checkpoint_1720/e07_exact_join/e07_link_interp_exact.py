"""Exact reconstruction wiring check; oracle is actual native D4 source harmonic only."""
from fractions import Fraction as F
from math import comb,prod,isqrt
from itertools import product
import e07_one_link_harmonic as W
import sympy as s
def inds(d):
 return [(i,j,k) for i in range(d+1) for j in range(d+1-i) for k in range(d+1-i-j)]
def xyz(a):return (F(1+3*a[0],192),F(3*a[1],192),F(3*a[2],192))
def coeffs(vals,d):
 ds={}
 for a in inds(d):
  out=F(0)
  for t in product(*(range(z+1) for z in a)):
   out+=(-1)**(sum(a)-sum(t))*prod(comb(i,j) for i,j in zip(a,t))*vals[t]
  if out:ds[a]=out
 return ds
def ingest(packets,d):
 va={};vb={}
 if set(packets)!=set(inds(d)):raise ValueError('incomplete/extra native lattice')
 for a,row in packets.items():
  rad=1-sum(x*x for x in xyz(a))
  if not (type(row) is tuple and len(row)==3 and all(type(t) is F for t in row)):
   raise ValueError('nonexact algebraic receipt')
  if row[0]!=rad or rad<=0 or isqrt(rad.numerator)**2==rad.numerator and isqrt(rad.denominator)**2==rad.denominator:
   raise ValueError('unverified quadratic field')
  va[a],vb[a]=row[1:]
 B=coeffs({a:vb[a] for a in inds(d-1)},d-1)
 for a in inds(d):
  want=sum(t*prod(comb(i,j) for i,j in zip(a,b))for b,t in B.items() if all(i>=j for i,j in zip(a,b)))
  if vb[a]!=want:raise ValueError('B degree or oracle mismatch')
 return coeffs(va,d),B
def main():
 # The original native local residue on Cartan slice independently found by exact clover.
 assert s.expand(W.coef+W.w/5-W.z/10)==0
 data={a:(1-sum(x*x for x in xyz(a)),xyz(a)[2]/10,F(-1,5))for a in inds(17)}
 assert all((192**2*row[0]).denominator==1 and int(192**2*row[0])%3==2 for row in data.values())
 c,e=ingest(data,17)
 assert c=={(0,0,1):F(1,640)} and e=={(0,0,0):F(-1,5)}
 b=data.copy();b[(0,0,0)]=(data[(0,0,0)][0],0.,F(-1,5))
 try:ingest(b,17)
 except ValueError:pass
 else:raise AssertionError('accepted fit-only float')
 print('PASS exact native source coefficient, 1140 quadratic oracle points; paired real bound',2*len(inds(16))+len(inds(17))-len(inds(16)))
if __name__=='__main__':main()
