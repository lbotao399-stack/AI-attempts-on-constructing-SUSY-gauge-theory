from pathlib import Path
from fractions import Fraction as Q
from math import factorial,isqrt
from itertools import permutations,product
from collections import Counter
import json
zero=(0,0)
points=[]
for i in range(4):
 for s in (-4,4):points.append(tuple((s,0) if j==i else zero for j in range(4)))
for V in product((-2,2),repeat=4):points.append(tuple((a,0) for a in V))
a=[zero,(2,0),(1,1),(-1,1)]
for p in permutations(range(4)):
 if sum(p[j]>p[k] for j in range(4) for k in range(j+1,4))%2:continue
 for s in product((-1,1),repeat=3):
  points.append(tuple(zero if not j else tuple(x*s[j-1] for x in a[j]) for j in p))
assert len(set(points))==120
def dot(i,j):
 return (sum(a*c+5*b*d for (a,b),(c,d) in zip(i,j)),sum(a*d+b*c for (a,b),(c,d) in zip(i,j)))
rows=[Counter(dot(a,b) for b in points) for a in points]
assert all(c==rows[0] for c in rows) and rows[0][16,0]==1
def mul(a,b):
 return a[0]*b[0]+5*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def bess(n,x):
 a=Q(x,2)**n/factorial(n);s=a
 for j in range(1,41):
  a*=Q(x*x,4*j*(j+n));s+=a
 rem=a*Q(x*x,4*41*(41+n))/(1-Q(x*x,4*42*(42+n)))
 return s,s+rem
def sqrt_up(x):
 c=10**14
 return Q(isqrt((x*c*c).numerator//(x*c*c).denominator)+1,c)
E={}
for n in range(31):
 a0=a1=Q()
 for (a,b),w in rows[0].items():
  x=(Q(a,16),Q(b,16))
  p,t=(Q(0),Q(0)),(Q(1),Q(0))
  for _ in range(n):
   m=mul(x,t);p,t=t,(2*m[0]-p[0],2*m[1]-p[1])
  a0+=w*t[0];a1+=w*t[1]
 assert a1==0 and a0>=0
 E[n]=a0/Q(120*(n+1))
assert all(E[n]==0 for n in range(1,12))
B=bess(1,8)[0]
terms={n:(n+1)**2*bess(n+1,8)[1]/B*sqrt_up(E[n]) for n in range(12,31,2)}
# Relative step ratio beyond 30; use worst harmonic product norm 1 on the residual.
ratio=Q(33,31)**2*Q(16,32*33)
assert ratio<Q(1,50)
tail=31**2*bess(31,8)[1]/B*ratio/(1-ratio)
e=sum(terms.values())+tail
assert e<Q('.005')
# 120 axial l0 W/H near jet fixture. Assumes exact stored decimal intervals are padded for serialization.
line=json.loads(Path('near_replayed_120.txt').read_text().splitlines()[0],parse_float=Q)
assert line['row_l']==line['col_l']==0 and line['atoms']==120
lo,hi=line['jets'][0];lo*=1-Q('1e-16');hi*=1+Q('1e-16')
# Replacing left V0 by lambda0(0,v) costs relative <3.138e-11 per rail,
# once in each law, and all eight free even nodes' auxiliary degrees ≤8.
p=(1+Q('3.138e-11'))**2
m=(1-Q('3.138e-11'))**2
lower=lo*m/(p*(1+e)**8)
upper=hi*p/(m*(1-e)**8)
D=10**48
interval=[str((lower//D)*D),str(((-(-upper//D)))*D)]
print(json.dumps(dict(antipodal_pair_inner_product_hist={str(k):v for k,v in rows[0].items()},
     rms_zonal_upper={n:str(sqrt_up(E[n])) for n in range(12,31,2)},
     exponential_uniform_relative_bound=float(e),haar00_value_bracket=interval,
     table8_product_band=[float((1-e)**8),float((1+e)**8)],
     no_Haar_derivative_bound=True,atomic_degree=11,fields_max=8),indent=2))
