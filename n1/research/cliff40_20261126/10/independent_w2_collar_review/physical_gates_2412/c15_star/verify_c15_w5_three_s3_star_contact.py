from fractions import Fraction as F
from math import factorial
from functools import lru_cache
z=F(6931471805599453,10**16)
loglo=2*sum(F(1,3)**(2*k+1)/F(2*k+1) for k in range(24))
loghi=loglo+2*F(1,3)**49/(49*(1-F(1,9)))
assert z<loglo<loghi<z+F(1,10**15)
L=16; M=30
fac=[factorial(j) for j in range(120)]
def linpoly(a,b,c,n):
    return {(i,j):F(fac[n],fac[i]*fac[j]*fac[n-i-j])*a**(n-i-j)*b**i*c**j
            for i in range(n+1) for j in range(n+1-i)}
def pol(K,score=None):
    p={}
    for n in range(L+1):
     c=z**(2*n)/F(4**n*fac[n]*fac[n+1])
     if score is not None:
      if not n: continue
      c*=2*n/z
     for (i,j),v in linpoly(*K,n-(score is not None)).items():
      if score is None:
       p[i,j]=p.get((i,j),0)+c*v
      else:
       p[i,j]=p.get((i,j),0)+score[0]*c*v
       p[i+1,j]=p.get((i+1,j),0)+score[1]*c*v
    return p
@lru_cache(None)
def mom(i,j):
    if i%2 or j%2: return F(0)
    return F(fac[i]*fac[j],4**((i+j)//2)*fac[i//2]*fac[j//2]*fac[(i+j)//2+1])
exp=[(4*z)**m/fac[m] for m in range(M+1)]
@lru_cache(None)
def expmom(i,j):return sum(exp[m]*mom(i+m,j) for m in range(i%2,M+1,2)) if j%2==0 else 0
def multavg(P,Q):
  return sum(a*b*expmom(i+k,j+l) for (i,j),a in P.items() for (k,l),b in Q.items() if (j+l)%2==0)
B=(30,20,4); C=(38,12,12)
ZB=pol(B); ZC=pol(C)
NB=pol(B,(5,2)); NC=pol(C,(1,6))
d=multavg(ZB,ZC); s=multavg(ZB,NC); t=multavg(NB,ZC); m=multavg(NB,NC)
et=(F(3)**(M+1)/fac[M+1])/(1-F(3)/(M+2))
n=L+1
zt=(F(9)**n/(fac[n]*fac[n+1]))/(1-F(9,(n+1)*(n+2)))
ut=(F(2*n)*F(9)**(n-1)/(4*fac[n]*fac[n+1]))/(1-F(9,n*(n+2)))
lt=max(zt,6*ut)
err=512**2*et+33*1025*lt+20*2**20*F(1,10**15)
assert err<F(1,10**5)
raw=m*d-s*t
delta=err*(abs(m)+abs(d)+abs(s)+abs(t)+2*err)
print("raw diagnostics",*[float(x) for x in (d,s,t,m)],"err",float(err),"raw determinant",float(raw),"bound",float(delta))
lo=(raw-delta)/(d+err)**2
hi=(raw+delta)/(d-err)**2
print("contact limits",float(lo),float(hi))
assert F(56796204,10**10)<lo<hi<F(56796214,10**10)
assert F(503,1000)<(s-err)/(d+err)<(s+err)/(d-err)<F(505,1000)
assert F(664,1000)<(t-err)/(d+err)<(t+err)/(d-err)<F(666,1000)
assert 196*600*43**4*21*F(1,10**22)<F(1,10**9)

