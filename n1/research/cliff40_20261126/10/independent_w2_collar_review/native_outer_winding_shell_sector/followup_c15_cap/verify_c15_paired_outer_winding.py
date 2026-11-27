from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod,factorial
from functools import lru_cache
W=Counter(map(sum,product((-1,0,1),repeat=4)))
P=[[sum(n for x,n in W.items() if (c+x)%6==y) for y in range(6)] for c in range(6)]
C=[sum(r%6==s for r in range(-21,22)) for s in range(6)]
ST=((0,0,0),)+tuple(tuple(s%6 if i==j else 0 for i in range(3)) for j in range(3) for s in (-1,1))
def ff(t):return (t-2)//6
@lru_cache(None)
def groups(c):
 counts=Counter()
 for mask in product((0,1),repeat=3):
  B=[j for j in range(3) if mask[j]]; A=[j for j in range(3) if not mask[j]]
  perm=factorial(len(B))*factorial(len(A))*43**len(B)
  # fraction denominator 81^4, counting temporal target and all spatial target coordinates.
  for rr in product(range(6),repeat=len(A)):
   m=perm*prod(C[r] for r in rr)
   feat=sum(prod(P[c[j+1]][x[j]] for j in B)*81**len(A) for x in ST if all((c[j+1]+r)%6==x[j] for j,r in zip(A,rr)))
   for r0 in range(-21,22):
    tm=sum(w for v,w in W.items() if ff(c[0]+v)!=ff(c[0]+r0))
    counts[feat*tm]+=m
 assert sum(counts.values())==43**4*24
 return dict(counts)
Q=[]
for c in product((0,3),repeat=4):
 for a in range(1,4):
  if c[a]!=0:continue
  d=tuple(c[j]+(3 if j==a else 0) for j in range(4))
  # exact two marked positive spatial links
  if a==1 and c[2:]==(0,0):continue
  g,h=groups(c),groups(d)
  p=sum(u*v for x,u in g.items() for y,v in h.items() if 4*(x+y)*10**8>=(10**8-2*507)*81**4)
  Q.append(F(p,(43**4*24)**2))
from math import factorial
from pathlib import Path
import hashlib
d=Path(__file__).resolve().parent
for f,sha in (
 ('verify_c15_seven_spatial_inverse_reflection.py','2eaf46d12ccd5b9dbb15659c28490d289881bfcb81a00bb0b1701a0c2e326f7e'),
 ('verify_c15_seven_root_favorable.py','5154fa88e5992ce0b628ee65abb99acb18f21c12457ef118fc87109ff97d8e1d')):
 assert hashlib.sha256((d/f).read_bytes()).hexdigest()==sha
assert sum(Q)==F(2839786660517,3261823333284)
eps=F(1,10**8); delta=F(1,512*43**8)
# At 16 close neighborhoods of 43 boxes, axial path lengths 4*42+4*21 each endpoint, connector length3.
assert 2*(4*42+4*21)+3==507
assert 27-sum(Q)/2-22*36*eps**2>F(26564,1000)
assert 3**14*576**7*(16*(eps+delta))**21<F(1,10**30)
# Base physical winding stripe bound, after one-sided factor-2 symmetrized Taylor.
assert F(26,100)**2<1-F(95,100)**2
assert F(112,3)/F(95,100)<50
stripe=7*20*eps*50
assert stripe==F(7,10**5)
def es(x):
 l=sum(x**k/factorial(k) for k in range(36))
 return l,l+x**36/factorial(36)/(1-x/37)
dw=8*6*(4*6**4-7)*eps
dnu=es(2*dw)[1]; assert dnu<F(1005,1000)
loA,hiA=F(348,1000),F(5684,10000)
loC,hiC=1-hiA,1-loA
tiny=F(1,10**30)
assert (loA-stripe-tiny)/dnu>F(345,1000)
assert dnu*(hiA+stripe)<F(572,1000)
assert (loC-stripe)/dnu>F(429,1000)
assert dnu*(hiC+stripe)<F(656,1000)
G=F(47,2592)
xx=32*eps/G
assert 7776*xx/(1-xx)<F(138,1000)
assert es(F(138,1000))[1]<F(115,100)
def cont(m,basem,range_,add):
 q=dnu*(basem*m+range_*stripe)/(basem-stripe-tiny)
 assert q<F(1006,1000)*m+add
 return F(1006,1000)*m+add
w0=F(1,10)+F(102,1000)/F(776,1000)
w1=F(1,10)+F(279,10000)/F(776,1000)
N0=F(2519509397,830768643); N1=F(395682950,92307627)
for p,b0,b1,s0,s1,lo,up in ((loA,F(388,1000),F(432,1000),F(140,1000),F(187,1000),156,6440),(loC,F(352,1000),F(388,1000),F(124,1000),F(151,1000),161,6170)):
 d0,d1=[cont(m,p,2,F(5,10000)) for m in (b0,b1)]
 v0,v1=[cont(m,p,4,F(1,1000)) for m in (s0,s1)]
 L=F(20249,100000)*F(26564,1000)-F(138,1000)-w0*v0-6*w1*v1
 assert es(L)[0]>lo
 D=(16-2*F(283,200)*(N0*d0+N1*d1+16*507*eps))*(1-tiny/(p-stripe-tiny))
 assert 10326*F(8531,10000)*(1-F(3665,100000)*D)<up
eta=F(1,10**5);zhi=F(693147180560,10**12)
assert es(64*zhi*eta)[1]<F(1001,1000)
al=F(345,1000)*156/F(1001,1000)
cl=F(429,1000)*161/F(1001,1000)
au=F(572,1000)*F(142,100)*F(115,100)*6440*F(1001,1000)
cu=F(656,1000)*F(142,100)*F(115,100)*6170*F(1001,1000)
assert al/(al+cu)>F(80,10000)
assert au/(au+cl)<F(9887,10000)
print('PASS positive full outer independent caps and true winding event .0080<p<.9887')
