#!/usr/bin/env python3
"""Exact finite checks for the compound FE(18) exponent/normal-jet algebra.
No interacting estimate, contact limit or physical coefficient is tested."""
from fractions import Fraction as F
import itertools as it, random, math

def add(*ps):
 d={}
 for p in ps:
  for k,v in p.items(): d[k]=d.get(k,0)+v
 return {k:v for k,v in d.items() if v}

def sc(c,p):return {k:c*v for k,v in p.items() if c*v}

def mul(p,q,par):
 d={}
 for a,u in p.items():
  for b,v in q.items():
   if set(a)&set(b):continue
   sign=(-1)**sum(par[i]*par[j] for i in a for j in b if i>j)
   k=tuple(sorted(a+b));d[k]=d.get(k,0)+sign*u*v
 return {k:v for k,v in d.items() if v}

def der(p,k,par):
 d={}
 for a,u in p.items():
  if k not in a:continue
  j=a.index(k);b=a[:j]+a[j+1:]
  v=(-1)**sum(par[i] for i in a[:j])*u
  d[b]=d.get(b,0)+v
 return {k:v for k,v in d.items() if v}

def expnil(p,par):
 d=t={():F(1)}
 for k in range(1,len(par)+1):
  t=sc(F(1,k),mul(t,p,par))
  if not t:break
  d=add(d,t)
 return d

def run():
 rng=random.Random(305962964)
 num=0;mut=0;source_support=0
 for nsrc in range(2,6):
  for trial in range(30):
   # First four variables are exterior fields; the remaining are nilpotent sources with assigned physical parity.
   par=[1]*4+[rng.randrange(2) for _ in range(nsrc)]
   S={}
   for k in range(1,nsrc+1):
    for I in it.combinations(range(4,4+nsrc),k):
     for nf in range(5):
      if (sum(par[i] for i in I)+nf)%2:continue
      for A in it.combinations(range(4),nf):
       if rng.randrange(3):continue
       S[A+I]=F(rng.choice([-3,-2,-1,1,2,3]))
   if not S:continue
   e=expnil(S,par)
   D={():F(1)} if trial%2 else {(0,):F(1)}
   l,m=rng.sample(range(4),2)
   lhs=mul(D,der(der(e,m,par),l,par),par)
   S_l,S_m=der(S,l,par),der(S,m,par)
   # D is a left coefficient; do not differentiate it.
   rhs=mul(mul(D,add(der(S_m,l,par),mul(S_l,S_m,par)),par),e,par)
   assert lhs==rhs,(nsrc,trial,l,m)
   wrong=mul(mul(D,add(der(S_m,l,par),sc(-1,mul(S_l,S_m,par))),par),e,par)
   mut+=wrong!=lhs
   # Explicit source-set partition rule: each differentiated exponent block is nonempty.
   cross={}
   Ablocks={}
   for a,v in S_l.items(): Ablocks.setdefault(tuple(i for i in a if i>=4),{})[a]=v
   Bblocks={}
   for a,v in S_m.items(): Bblocks.setdefault(tuple(i for i in a if i>=4),{})[a]=v
   for I,A in Ablocks.items():
    for J,B in Bblocks.items():
     assert I and J
     if set(I)&set(J):continue
     cross=add(cross,mul(A,B,par));source_support+=1
   assert cross==mul(S_l,S_m,par)
   num+=1
 assert mut>0
 print('PASS',num,'complete exponent second-derivative identities;',source_support,'disjoint source-block pairs;',mut,'sign mutants detected')

def jets():
 from sympy import symbols, diff, Rational, simplify
 z,u,v=symbols('z u v')
 # Tangential profile h(z); normal jets up to total 4 are independent.
 inds=[(a,b) for a in range(5) for b in range(5-a)]
 count=0
 for a,b in inds:
  Phi=(z**2+z+1)*u**a*v**b/Rational(math.factorial(a)*math.factorial(b))
  for c,d in inds:
   x=diff(Phi,u,c,v,d).subs({u:0,v:0})
   assert simplify(x-((z*z+z+1) if (a,b)==(c,d) else 0))==0
   count+=1
 print('PASS',count,'independent normal-jet tests')
if __name__=='__main__':
 run();jets()
