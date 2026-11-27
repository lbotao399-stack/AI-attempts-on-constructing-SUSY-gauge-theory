from fractions import Fraction as F
from math import factorial
from functools import lru_cache
z=F(6931471805599453,10**16)
loglo=2*sum(F(1,3)**(2*k+1)/F(2*k+1) for k in range(24))
loghi=loglo+2*F(1,3)**49/(49*(1-F(1,9)))
assert z<loglo<loghi<z+F(1,10**15)
L=16; M=29
fact=[factorial(i) for i in range(100)]
def linpoly(a,b,c,n):
    return {(i,j):F(fact[n],fact[i]*fact[j]*fact[n-i-j])*a**(n-i-j)*b**i*c**j
            for i in range(n+1) for j in range(n+1-i)}
@lru_cache(None)
def mom(i,j):
    if i%2 or j%2:return F(0)
    return F(fact[i]*fact[j],4**((i+j)//2)*fact[i//2]*fact[j//2]*fact[(i+j)//2+1])
# B is invariant in the two exteriors: (5,1) in units of z.
e={(i,j):(5*z)**i*z**j/F(fact[i]*fact[j]) for i in range(M+1) for j in range(M+1-i)}
@lru_cache(None)
def taylor_mom(i,j):
    return sum(q*mom(i+k,j+l) for (k,l),q in e.items() if (i+k)%2==(j+l)%2==0)
def calc(p0,p1):
    K=(F(p0*p0+p1*p1+4),F(4*p0),F(4*p1))
    raws=[F(0)]*4
    for n in range(L+1):
      c=z**(2*n)/F(4**n*fact[n]*fact[n+1])
      poly=linpoly(*K,n)
      for (i,j),v in poly.items():
       raws[0]+=c*v*taylor_mom(i,j)
       raws[2]+=c*v*taylor_mom(i+1,j)
      if n>0:
       poly=linpoly(*K,n-1)
       c*=2*n/z
       for (i,j),v in poly.items():
        raws[1]+=c*v*(p0*taylor_mom(i,j)+2*taylor_mom(i+1,j))
        raws[3]+=c*v*(p0*taylor_mom(i+1,j)+2*taylor_mom(i+2,j))
    return raws
# exp tail at |B . k|<21/5, and radial-series tail r²/4 <9.
et=(F(21,5)**(M+1)/fact[M+1])/(1-F(21,5)/(M+2))
n=L+1
zt=(F(9)**n/(fact[n]*fact[n+1]))/(1-F(9,(n+1)*(n+2)))
ut=(F(2*n)*F(9)**(n-1)/(4*fact[n]*fact[n+1]))/(1-F(9,n*(n+2)))
# K gradient multiplier |P0+2k0| z <6. e^6<512, e^(21/5)<128.
err=512*et+129*max(zt,6*ut)+14*2**14*F(1,10**15)
assert err<F(1,10**8)
for p0,p1 in ((5,1),(3,-1)):
 d,s,t,m=calc(p0,p1)
 assert d>1
 cov=m*d-s*t
 de=err*(abs(m)+abs(d)+abs(s)+abs(t)+2*err)
 assert cov-de>0
 lo=(cov-de)/(d+err)**2
 hi=(cov+de)/(d-err)**2
 if p0==5: assert F(861330722,10**11)<lo<hi<F(861330729,10**11)
 else: assert F(1388360637,10**11)<lo<hi<F(1388360650,10**11)
 print((p0,p1),float(lo),float(hi),float(err))

