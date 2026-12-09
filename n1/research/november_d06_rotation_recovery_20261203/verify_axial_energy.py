#!/usr/bin/env python3
"""Independent, exact discrete checks, not verification of a Wilson measure theorem."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb,prod
# Temporal root-of-unity modes 0, pi/2, pi, 3pi/2, exact rational cos.
ax=0
for N in (4,8,12,20,32):
  for v in (Q(0),Q(1,4),Q(2,3),Q(29,31),Q(1)):
    real=[]
    for j,c in enumerate((1,0,-1,0)):
      cs=lambda t:(1,0,-1,0)[j*t%4]
      f=sum(cs(t)*v**(t-1) for t in range(1,N))
      assert f==sum(cs(t)*v**(N-t-1) for t in range(1,N))
      if v!=1:assert f==((1+v**N)*c-v-v**(N-1))/(1-2*v*c+v*v)
      else: assert f==(N-1 if j==0 else -1)
      real.append(f);ax+=1
    assert real[0]>=real[1]>=real[2] and real[1]==real[3]
print('exact temporal Fourier±reversal values, including v=1:',ax)

# A genuine 4D grid; all characters at N=4 belong to {1,i,-1,-i}.
N=4; pts=list(product(range(N),repeat=4)); V=len(pts)
roots=((1,0),(0,1),(-1,0),(0,-1))
def phase(k,x):return sum(ki*xi for ki,xi in zip(k,x))%4
def trans(x,h):return tuple((a+b)%N for a,b in zip(x,h))
# Nonnegative shifted anisotropic bump with nonconstant finite support.
chi={x:prod((3,1,0,1)[xi] for xi in x)*(1+(x[0]==1)) for x in pts}
Z=sum(a*a for a in chi.values())
W={}
for k in pts:
  u=[sum(chi[x]*roots[phase(k,x)][j] for x in pts) for j in (0,1)]
  W[k]=sum(y*y for y in u)
assert sum(W.values())==V*Z
for h in pts:
  A=sum(chi[x]*chi[trans(x,h)] for x in pts)
  assert 0<=A<=Z
  assert 2*(Z-A)==sum((chi[x]-chi[trans(x,h)])**2 for x in pts)
  assert sum(W[k]*roots[phase(k,h)][0] for k in pts)==V*A
  assert sum(W[k]*roots[phase(k,h)][1] for k in pts)==0
print('4D normalized compact autocorrelation/DFT identities:',V)

# Exact bin count on multiple finite tori with both even boundary ties and odd N.
dbc=0
for N in (3,4,8,13,31,64,125,128):
  ns=Counter((1+min(j,N-j)).bit_length()-1 for j in range(N))
  assert all(n<=2*(2**s) for s,n in ns.items())
  counts=Counter()
  for g in product(ns,repeat=4):counts[sum(g)]+=prod(ns[i] for i in g)
  assert sum(counts.values())==N**4
  for s,n in counts.items():
    assert n<=16*(2**s)*comb(s+3,3)
    dbc+=1
print('4D dyadic total-bin bound checks:',dbc)

# Finite exponents without floating-point powers; B=delta^(-1/6) and L=beta^(1/4).
for t in (2,3,5,11):
  beta=t**48; delta=Q(1,t**6);B=t;L=t**12
  assert delta*B**4==Q(1,B**2)==Q(1,t**2)
  assert Q(1,L)==delta**2 and Q(L**3,beta)==delta**2
  assert Q(1,t**2)**24==Q(1,beta)

# Exact oriented free-group words, independent of the choice of SU(2) links.
def rev(w):return [(p,i,-s) for p,i,s in reversed(w)]
def red(w):
  out=[]
  for p,i,s in w:
    if out and out[-1]==(p,i,-s):out.pop()
    else:out.append((p,i,s))
  return out
def path(x,d):
  out=[]
  for i in d:
    out.append((x,i,1)); x=tuple(t+(k==i) for k,t in enumerate(x))
  return out
def shift(x,i,l=1):return tuple(t+l*(k==i) for k,t in enumerate(x))
def face(x,i,j):return path(x,[i,j])+rev(path(x,[j,i]))
x=(1,2,-3,0); strips=cubes=0
for i in range(4):
  for j in range(4):
    if i==j:continue
    for l in (1,2,3,8,23):
      raw=[]
      for k in reversed(range(l)):
        rail=path(x,[i]*k);raw+=rail+face(shift(x,i,k),i,j)+rev(rail)
      assert red(raw)==red(path(x,[i]*l+[j])+rev(path(x,[j]+[i]*l)))
      strips+=1
for tri in combinations(range(4),3):
  i,j,k=tri
  seq=((i,j,k),(j,i,k),(j,k,i),(k,j,i),(k,i,j),(i,k,j),(i,j,k))
  cube=[]; incid=Counter()
  for s,t in zip(seq,seq[1:]):
    n=next(a for a in range(3) if s[a]!=t[a])
    rail=path(x,s[:n]); z=shift(x,s[0]) if n else x
    a,b=s[n:n+2]; inc=tuple(sorted((a,b)))
    incid[(inc,z)]+=1 if a<b else -1
    local=rail+face(z,a,b)+rev(rail)
    assert red(local)==red(path(x,s)+rev(path(x,t)))
    cube+=local
  assert not red(cube)
  # Oriented faces equal ordinary forward d (or its global negative);
  # permutations fixing the given tri orientation determine the sign.
  signs=[]
  for idx,a in enumerate(tri):
    rem=tuple(b for b in tri if b!=a)
    signs.append(incid[(rem,shift(x,a))]*((-1)**idx))
    assert incid[(rem,x)]==-incid[(rem,shift(x,a))]
  assert len(set(signs))==1 and abs(signs[0])==1
  cubes+=1
print('oriented free-group fundamental strips / signed cube words:',strips,cubes)
