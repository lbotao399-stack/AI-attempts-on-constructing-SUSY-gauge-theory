"""Independent R119 central replay. Finite identities, not Monte Carlo estimates."""
from itertools import product, combinations
from fractions import Fraction as F
from math import comb, prod
from collections import Counter
I=(1,0,0,1); Z=(0,0,0,0)
def mm(a,b):return tuple(sum(a[2*i+t]*b[2*t+j] for t in range(2)) for i in range(2) for j in range(2))
def mw(x):
 s=I
 for t in x:s=mm(s,t)
 return s
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def inv(a):
 assert a[0]*a[3]-a[1]*a[2]==1
 return (a[3],-a[1],-a[2],a[0])
X=[(1,2,0,1),(1,0,3,1),(0,1,-1,2),(2,1,1,1)]
Y=[(1,0,1,1),(2,1,1,1),(1,-1,2,-1),(1,1,2,3)]
assert mm(X[0],Y[0])!=mm(Y[0],X[0])
def subsets(ids,j):return map(set,combinations(ids,j))
words=[(0,1,0,2,0,3,0,1),(1,2,3,2,1,0,2,0),(3,2,1,0,1,2,3),(0,1,2,3),(1,1,1,1,1)]
n=0; nh=0
for word in words:
 for threshold in [1,2,3,40]:
  count=Counter(word)
  # Include arbitrarily varying local frame at each internal vertex;
  # the assigned inverse uses the reversed original transport, not -(Y-X).
  for rev in (0,1):
   A=[X[k%4] for k in range(len(word)+1)]
   xx=[mm(mm(A[i],inv(X[e]) if ((i+rev)%2) else X[e]),inv(A[i+1])) for i,e in enumerate(word)]
   yy=[mm(mm(A[i],inv(Y[e]) if ((i+rev)%2) else Y[e]),inv(A[i+1])) for i,e in enumerate(word)]
   ids=[i for i,e in enumerate(word) if count[e]<=threshold];heavy=set(range(len(word)))-set(ids)
   # Independent degree coefficient recurrence in a central marker z:
   # interpolate ONLY light positions between X and Y; heavy always Y.
   pol=[I]
   for i in range(len(word)):
    new=[Z]*(len(pol)+(i not in heavy))
    for j,x in enumerate(pol):
     new[j]=plus(new[j],mm(x,yy[i] if i in heavy else xx[i]))
     if i not in heavy:new[j+1]=plus(new[j+1],mm(x,minus(yy[i],xx[i])))
    pol=new
   for h in range(1,len(ids)+2):
    keep=Z
    for t in pol[:h]:keep=plus(keep,t)
    remainder=Z
    for first in subsets(ids,h):
     last=max(first)
     term=mw(yy[i] if i in heavy or i>last else (minus(yy[i],xx[i]) if i in first else xx[i]) for i in range(len(word)))
     remainder=plus(remainder,term)
    assert plus(keep,remainder)==mw(yy)
    n+=1
    for k in range(min(h,len(ids)+1)):
     for s in subsets(ids,k):
      touched={word[i] for i in heavy|s}
      assert len(touched)<=len(word)//(threshold+1)+k
      nh+=1
# Worst repeated-face power envelope: for v=2, n_p^n_p <= Q^n_p.
# Negative signed-mass → absolute identity for arbitrary nonnegative weights.
np=0
for ns in product(range(1,7), repeat=3):
 Q=max(ns);h=sum(ns);assert prod(a**a for a in ns)<=Q**h;np+=1
for v in product(range(5),repeat=3):
 weights=[F(15,10),F(-1,10),F(6,10)]
 z=sum(weights);za=sum(map(abs,weights)); neg=sum(-q for q in weights if q<0)
 signed=sum(a*b for a,b in zip(v,weights))
 ab=sum(a*abs(b) for a,b in zip(v,weights))/za
 assert ab<=abs(signed)/z+2*max(v)*neg/z
# Half-cut polynomial degree and PW costs. Integer spin basis, no per-run count.
for d in range(1,120):
 assert sum((2*j+1)**3 for j in range(d+1))<=(2*(d+1))**4
# Certified real physical exponent comparison via atanh expansion:
# 2.2 log(10/7)>2.2*2*3/17>0.7764>3/4+1/50.
assert F(22,10)*2*F(3,17)>F(3,4)+F(1,50)
print(f'{n} heavy/light noncommuting framed truncations; {nh} roster counts; {np} repeated-moment degree bounds; 125 signed-to-absolute inequalities; 119 PW cost bounds; exact squared raw-tail margin > 0.02.')
