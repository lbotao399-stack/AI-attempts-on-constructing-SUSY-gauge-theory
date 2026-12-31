#!/usr/bin/env python3
"""Exact finite-mode free Fock identity for mixed normal-Wick ordered words.
Finite rational heat multipliers, Bargmann boson basis and CAR signs.
Regression of OS Wick pairing formula, not continuum Gaussian construction."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
rng=Random(314)
vac={(0,0,0,0):F(1)}
heat=[F(1,2),F(1,3),F(1,2),F(1,5)]
def add(dst,key,v):
 if v:dst[key]=dst.get(key,F(0))+v
 if key in dst and dst[key]==0:del dst[key]
def op(state,odd,mode,create):
 dst={}; i=mode+(2 if odd else 0)
 for occ,c in state.items():
  n=occ[i]
  if odd:
   if create==(n==1):continue
   d=(-1)**sum(occ[2:i]); m=1 if create else 0
  else:
   if not create and not n:continue
   d=1 if create else n; m=n+(1 if create else -1)
  q=list(occ);q[i]=m;add(dst,tuple(q),c*d)
 return dst
def wickslot(letters,state):
 out={}
 # Each factor chooses creation/annihilation and its mode.
 for choices in product([(False,0),(False,1),(True,0),(True,1)],repeat=len(letters)):
  ops=[(odd,mode,cr,u[mode]) for (odd,u),(cr,mode) in zip(letters,choices)]
  c=F(1)
  for _,_,_,v in ops:c*=v
  if not c:continue
  c*=(-1)**sum(odd1 and not cr1 and odd2 and cr2
               for i,(odd1,_,cr1,_) in enumerate(ops)
               for odd2,_,cr2,_ in ops[i+1:])
  ordered=[q for q in ops if q[2]]+[q for q in ops if not q[2]]
  v=state
  for odd,mode,cr,_ in reversed(ordered):v=op(v,odd,mode,cr)
  for key,b in v.items():add(out,key,c*b)
 return out
def shift(state,t):
 out={}
 for occ,c in state.items():
  for n,k in zip(occ,heat):c*=k**(n*t)
  add(out,occ,c)
 return out
def state(word):
 v=vac
 for i in range(len(word)-1,-1,-1):
  t,L=word[i]; prev=word[i-1][0] if i else 0
  v=shift(wickslot(L,v),t-prev)
 return v
def inner(a,b):
 return sum((c*b.get(occ,F(0))*factorial(occ[0])*factorial(occ[1]) for occ,c in a.items()),F(0))
def reflection(word):return [(-t,list(reversed(L))) for t,L in reversed(word)]
def kernel(a,b):
 _,t,odd,u=a; _,s,other,v=b
 if odd!=other:return F(0)
 return sum((u[i]*v[i]*heat[i+(2 if odd else 0)]**(s-t) for i in range(2)),F(0))
def wick(word):
 legs=[(i,t,odd,u) for i,(t,L) in enumerate(word) for odd,u in L]
 def go(l):
  if not l:return F(1)
  a,*rest=l;out=F(0)
  for i,b in enumerate(rest):
   if a[0]!=b[0] and a[2]==b[2]:
    sg=(-1)**sum(q[2] for q in rest[:i]) if a[2] else 1
    out+=sg*kernel(a,b)*go(rest[:i]+rest[i+1:])
  return out
 return go(legs)
def word():
 n=rng.randint(1,3)
 return [(t,[(bool(rng.randrange(2)),tuple(F(rng.randint(-2,2),rng.randint(1,2)) for _ in range(2)))
       for _ in range(rng.randint(1,2))]) for t in range(1,n+1)]
words=[word() for _ in range(20)]
states=[state(w) for w in words]
for i,a in enumerate(words):
 for j,b in enumerate(words):
  assert wick(reflection(a)+b)==inner(states[i],states[j]),(i,j)
  # time shift of ket moves all open legs consistently
  assert wick(reflection(a)+[(t+2,L) for t,L in b])==inner(states[i],shift(states[j],2))
print('PASS400 exact mixed Wick Gram entries, reflected order and CAR signs, plus all 400 shifted heat matrix elements.')
