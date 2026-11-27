from fractions import Fraction as F
from decimal import Decimal as D,localcontext
from math import factorial,comb
from itertools import product,combinations
from pathlib import Path
import json
# Native scalar Wilson reference h48; independent original 80-decimal Bessel radial coefficients.
with localcontext() as ctx:
 ctx.prec=85
 def h(n):
  k=n+1;t=D(24)**k/D(factorial(k));u=t
  for j in range(1,201):t*=D(24)**2/(j*(j+k));u+=t
  assert t<D('1e-175')
  return D(2*k)*D(-48).exp()*u/D(48)
 hv=[h(n)for n in range(8)]
 def mom(n,k):
  if n<0:return D(0)
  return hv[n] if not k else (mom(n+1,k-1)+mom(n-1,k-1))/2
 sx=[F(mom(0,k)/hv[0]) for k in range(8)]
def solve(A,b):
 r=[list(z)+[w] for z,w in zip(A,b)]; n=len(b)
 for i in range(n):
  j=next(j for j in range(i,n)if r[j][i]);r[i],r[j]=r[j],r[i]
  t=r[i][i];r[i]=[x/t for x in r[i]]
  for j in range(n):
   if i!=j:
    z=r[j][i];r[j]=[x-z*y for x,y in zip(r[j],r[i])]
 return [z[-1]for z in r]
# y=16(1-x). Gauss-Radau n=4 fixed y=0, remaining roots orthogonal to degree≤2 for y*dν.
m=[16**j*sum(F((-1)**k*comb(j,k))*sx[k]for k in range(j+1))for j in range(8)]
coef=solve([[m[i+j+1]for j in range(3)]for i in range(3)],[-m[i+4]for i in range(3)])
def poly(y):return y**3+sum(t*y**i for i,t in enumerate(coef))
grid=[F(i,128)for i in range(32*128+1)]; rr=[]
for a,b in zip(grid,grid[1:]):
 if poly(a)*poly(b)>=0:continue
 s=poly(a)>0
 for _ in range(105):
  c=(a+b)/2
  if (poly(c)>0)==s:a=c
  else:b=c
 rr.append(1-(a+b)/32)
assert len(rr)==3
rn=[F(1),*rr];ww=solve([[x**i for x in rn]for i in range(4)],sx[:4])
err=max(abs(sum(w*x**k for w,x in zip(ww,rn))-sx[k])for k in range(7))
assert err<F('1e-32') and min(ww)>0 and sum(ww)==1
# Positive exact angular degree7 Lebedev 26 (axes, two-axis and triple-axis vectors); parity proof via squares.
angular=[]
for n,w in [(1,F(1,21)),(2,F(4,105)),(3,F(9,280))]:
 for ix in combinations(range(3),n):
  for s in product((-1,1),repeat=n):
   angular.append((tuple((s[ix.index(i)] if i in ix else 0)for i in range(3)),n,w))
assert len(angular)==26 and sum(w for _,_,w in angular)==1
def df(n):
 return 1 if n<=0 else n*df(n-2)
for a,b,c in product(range(4),repeat=3):
 if a+b+c>3:continue
 target=F(df(2*a-1)*df(2*b-1)*df(2*c-1),df(2*(a+b+c)+1))
 actual=sum(w*F(s[0]*s[0],n)**a*F(s[1]*s[1],n)**b*F(s[2]*s[2],n)**c for s,n,w in angular)
 assert actual==target
# Degree6 full quaternion: angular parity; even angular factor uses (1-x^2)^k exactly.
assert rn[0]==1
print('native actual h48 positive degree6 Gauss-Radau x,w',[(float(x),float(w))for x,w in zip(rn,ww)],'moment residual',float(err),'true Emax squared',float(max(4*(1-x*x)for x in rn)))
print('actual common p/r rule count',1+26*3,'literal exact internal angular 26 to degree7; p/r Q times one quaternion degree≤6')
Path('e07_spatial_pr_degree6.json').write_text(json.dumps(dict(x=list(map(str,rn)),w=list(map(str,ww)),angular=[[list(s),n,str(w)]for s,n,w in angular],error=str(err)),indent=2))
