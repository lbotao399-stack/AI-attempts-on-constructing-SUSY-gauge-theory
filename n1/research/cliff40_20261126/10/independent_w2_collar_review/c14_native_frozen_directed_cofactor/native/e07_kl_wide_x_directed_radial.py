from math import comb,factorial
from fractions import Fraction as F
from mpmath import iv
from pathlib import Path
import json
iv.dps=50
N=260
err=F(48**(N+1),factorial(N+1))/(1-F(48,N+2))
assert err<F("1e-79")
def moment(j):
 def a(z): return F(comb(z,z//2),4**(z//2)*(z//2+1)) if z%2==0 else F(0)
 return sum(a(k+j)*F(48**k,factorial(k)) for k in range(N+1))
def band(lo,hi):
 a=iv.mpf(lo.numerator)/lo.denominator
 b=iv.mpf(hi.numerator)/hi.denominator
 return iv.mpf([a.a,b.b])
m=[moment(i)for i in range(6)]
M=[band(a-err,a+err)/band(m[0]-err,m[0]+err)for a in m]
f=lambda a:iv.mpf(a.numerator)/a.denominator
T=list(map(F,('.69','.78','.86','.92','.965','.995')))
W=[]
for i,x in enumerate(T):
 p=[F(1)]
 for j,y in enumerate(T):
  if i==j:continue
  q=[F(0)]*(len(p)+1)
  for k,v in enumerate(p):q[k]-=v*y/(x-y);q[k+1]+=v/(x-y)
  p=q
 W.append(sum(f(z)*a for z,a in zip(p,M)))
for j in range(6):
 z=sum(f(x**j)*w for x,w in zip(T,W))-M[j]
 assert z.a<=0<=z.b
assert sum(abs(w).b for w in W).b<5
print('exact rational nodes, normalized radial total variation ≤',sum(abs(w).b for w in W))
Path('e07_kl_wide_x_directed_radial.json').write_text(json.dumps(dict(scope='complete degree five native x radial beta48 under fixed exterior; no root fit',N=N,tail=str(err),nodes=list(map(str,T)),weights=[w._mpi_ for w in W]))+'\n')
