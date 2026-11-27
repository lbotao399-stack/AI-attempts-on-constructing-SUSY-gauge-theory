from fractions import Fraction as Q
from itertools import combinations,product
from collections import Counter
from math import factorial,comb
from native48_polymer import nb
from native48_nonflat import qsign
import json
x=(0,)*4
D=list(product(range(4),(-1,1)))
stars={p:nb(x,*p) for p in D}
def near(a):
 return {nb(a,d,s) for d,s in D}
per=Counter(z for o in stars.values() for z in near(o)-{x})
axial={p:nb(v,*p) for p,v in stars.items()}
diags={}
for p,q in combinations(D,2):
 if p[0]!=q[0]:diags[nb(stars[p],*q)]=(p,q)
assert len(axial)==8 and len(diags)==24
assert {a for a,v in per.items() if v==1}==set(axial.values())
assert {a for a,v in per.items() if v==2}==set(diags)
for o in stars.values():
 for d,s in D:
  assert qsign(o if s==1 else nb(o,d,-1),d,0,1)==1
sg={a:p[1]*q[1] for a,(p,q) in diags.items()}
for z,pair in diags.items():
 common=sorted(set(D)-set(pair))
 fixed={a:s for a,s in sg.items() if a!=z}
 for j,p in enumerate(common):fixed[axial[p]]=1 if j<3 else -1
 for p in pair:fixed[axial[p]]=sg[z]
 for v in (-1,1):
  trial={**fixed,z:v}
  A=[sum(trial[a] for a in near(o)-{x}) for o in stars.values()]
  assert Counter(A)==Counter({v:5,-v:3})
def mul(a,b):
 out=[Q()]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):out[i+j]+=v*w
 return out
def pw(a,n):
 out=[Q(1)]
 for _ in range(n):out=mul(out,a)
 return out
N=16
p=[sum(Q(comb(n,j),2**n*factorial(n)*factorial(n+1)) for n in range(j,N+1)) for j in range(N+1)]
m=[(-1)**j*v for j,v in enumerate(p)]
density=mul(pw(mul(p,m),3),pw(p,2))
mom=lambda j:Q() if j%2 else Q(factorial(j),4**(j//2)*factorial(j//2)*factorial(j//2+1))
mass=sum(v*mom(j) for j,v in enumerate(density))
# integral of signed difference on t>0, odd half moments as rational / pi.
odd=Q(2,3);num=Q()
for j in range(1,len(density),2):
 num+=2*density[j]*odd
 odd*=Q(j+1,j+4)
def at(x):
 y=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(25))
 return y-x**51/51,y
a,b=at(Q(1,5)),at(Q(1,239))
pilo,pihi=16*a[0]-4*b[1],16*a[1]-4*b[0]
tail=Q(2,factorial(N+1)*factorial(N+2))
E=8*3**7*tail
tv=( (num/pihi-E)/(mass+E), (num/pilo+E)/(mass-E))
assert Q(1923807321,10**10)<tv[0]<=tv[1]<Q(1923807322,10**10)
elementary=Q(9,10)**3*Q(7,33)/3
assert 24*elementary>1
print(json.dumps(dict(site=x,original_stars=len(stars),affected_axial=8,affected_diagonal=24,
  exact_each_diagonal_TV_lower=str(tv[0]),exact_each_diagonal_TV_upper=str(tv[1]),
  exact_diagonal_TV_descriptive=list(map(float,tv)),elementary_lower=str(elementary),
  actual_diagonal_only_dobrushin_lower=float(24*tv[0]),time_slice_diagonal_only_spectral_radius_lower=float(12*tv[0]),smallk_sufficient_contraction_upper_at_k_quarter='7/8'),indent=2))
