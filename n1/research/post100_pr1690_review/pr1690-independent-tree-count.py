"""Exact independent SU(3) b-free tree count: orthonormal Cartan and bitset exterior products."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
W=5
vars=[(c,i,j) for c in range(2) for i in range(W+1) for j in range(W+1) if i+j>0]
ix={v:i for i,v in enumerate(vars)}
def mul(p,q):
 out=defaultdict(int)
 for a,x in p.items():
  for b,y in q.items():
   if a&b:continue
   sign=0;z=b
   while z:
    bit=z&-z;sign ^= (a>>bit.bit_length()).bit_count()&1;z-=bit
   out[a|b]+=x*y*(-1 if sign else 1)
 return {k:v for k,v in out.items() if v}
# Taylor jet coefficients; orthonormal Cartan so diagonal contraction.
jets={}
for p in range(1,W+1):
 for q in range(1,W+1):
  t=defaultdict(int)
  for c in range(2):
   for i in range(1,p+1):
    for j in range(q):
     a=1<<ix[c,i,j]; b=1<<ix[c,p-i,q-j]
     for k,v in mul({a:i},{b:q-j}).items():t[k]+=v
  jets[p,q]={k:v for k,v in t.items() if v}
def ranks(w):
 keys=list(jets); vectors=defaultdict(list)
 def prod(start,x,y,m,v):
  if x==y==0:vectors[m].append(v);return
  for k in range(start,len(keys)):
   a,b=keys[k]
   if a<=x and b<=y:
    z=mul(v,jets[a,b])
    if z:prod(k,x-a,y-b,m+2,z)
 prod(0,w,w,0,{0:1})
 result={}
 for m,vs in vectors.items():
  piv={}
  for v in vs:
   z={p:Fraction(t) for p,t in v.items()}
   while z:
    p=max(z)
    if p not in piv:
     a=z[p];piv[p]={k:t/a for k,t in z.items()};break
    a=z[p]
    for k,t in piv[p].items():
     z[k]=z.get(k,0)-a*t
     if not z[k]:del z[k]
  result[m]=len(piv)
 return result
# Character coefficient over root coordinates: Laurent monomial weights of adjoint including 2 zero weights.
def index(w):
 roots=[(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)]
 factors=[(0,0,a,b) for a,b in roots]
 for p in range(w+1):
  for q in range(w+1):
   if p+q:
    factors.extend((p,q,a,b) for a,b in roots+[(0,0),(0,0)])
 d={(0,0,0,0):1}
 for p,q,a,b in factors:
  v=dict(d)
  for (i,j,x,y),c in d.items():
   if i+p<=w and j+q<=w:
    k=(i+p,j+q,x+a,y+b);v[k]=v.get(k,0)-c
  d={k:c for k,c in v.items() if c}
 assert d[w,w,0,0]%6==0
 return d[w,w,0,0]//6
for w in (4,5):
 r=ranks(w);e=index(w)
 print(w,"exact orthonormal Cartan product ranks",r,"Euler",e)
 assert r==({2:1,4:5,6:1} if w==4 else {2:1,4:8,6:7})
 assert e==(7 if w==4 else 15)
print("PASS: 16 even independent products, signed count 15, odd tree class necessarily exists.")
