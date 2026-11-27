from fractions import Fraction as F
from math import comb,factorial
import json
def prod(xs):
 p=1
 for x in xs:p*=x
 return p
def moment(k,j):
 # E[t^(2k) (1-t^2)^j], T^2 ~ Beta(1/2,3/2)
 return F(prod(2*i+1 for i in range(k))*prod(2*i+3 for i in range(j)),2**(k+j)*factorial(k+j+1))
def weights(kappa,N):
 return [F(kappa**(2*j),factorial(2*j)) for j in range(N+1)]
def inv(a):
 n=len(a); a=[r[:]+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
 for i in range(n):
  assert a[i][i]>0
  d=a[i][i]; a[i]=[x/d for x in a[i]]
  for j in range(n):
   if i!=j:
    d=a[j][i]; a[j]=[y-d*x for x,y in zip(a[i],a[j])]
 return [r[n:] for r in a]
def poly(kappa,N=44):
 wt=weights(kappa,N)
 out=[F(0)]*13
 for j in range(13):
  ns=list(range(j%2,13-j,2))
  if not ns:continue
  g=[[sum(w*moment((n+m)//2+r,j) for r,w in enumerate(wt)) for m in ns] for n in ns]
  h=inv(g)
  for ii,n in enumerate(ns):
   for ll,m in enumerate(ns):
    for q in range(j+1):
     out[(n+m)//2+q]+=(2*j+1)*h[ii][ll]*comb(j,q)*(-1)**q
 return out
def bern_max(a,segments):
 n=len(a)-1
 vals=[]
 for j in range(segments):
  l=F(j,segments); h=F(1,segments)
  c=[sum(a[r]*comb(r,i)*l**(r-i)*h**i for r in range(i,n+1)) for i in range(n+1)]
  vals.extend(sum(c[i]*F(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1))
 return max(vals)
def norm_upper(k,N=72):
 z=[F((k*k)**j,4**j*factorial(j)*factorial(j+1)) for j in range(N+1)]
 r=F(k*k,4*(N+1)*(N+2)); assert r<1
 return sum(z)+z[-1]*r/(1-r)
if __name__=="__main__":
 b=[]
 for k in range(0,48,1):
  K=bern_max(poly(k),8)
  upper=K*norm_upper(k+1)
  b.append(dict(kappa_lo=k,kappa_hi=k+1,rn_upper=(upper.numerator+upper.denominator-1)//upper.denominator))
 assert poly(0)==[F(455)]+[F(0)]*12
 assert norm_upper(48)<2*10**18
 print(json.dumps(dict(bins=b,max_rn_upper=max(z["rn_upper"] for z in b),scope="one-link fixed-rest independent Wilson proposal only"),indent=2))
