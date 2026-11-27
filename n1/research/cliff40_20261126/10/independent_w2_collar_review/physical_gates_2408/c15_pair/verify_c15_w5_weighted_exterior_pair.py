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
def mixed_interval(q,E,sgn=1):
 d,s,t,m=q
 det=m*d-s*t
 margin=E*(abs(m)+abs(d)+abs(s)+abs(t)+2*E)
 assert det>margin and d>E
 lo=(det-margin)/(d+E)**2
 hi=(det+margin)/(d-E)**2
 return (lo,hi) if sgn==1 else (-hi,-lo)
x=calc(5,1); y=calc(3,-1)
ratio=F(1,4096)
u=[x[i]+ratio*y[i]*(-1 if i in (1,3) else 1) for i in range(4)]
lo,hi=mixed_interval(u,err*(1+ratio))
assert F(86122444,10**10)<lo<hi<F(86122446,10**10)
p0=ratio*(y[0]-err)/(u[0]+err*(1+ratio))
p1=ratio*(y[0]+err)/(u[0]-err*(1+ratio))
assert F(10076,10**8)<p0<p1<F(10078,10**8)
xL,xH=mixed_interval(x,err)
yL,yH=mixed_interval(y,err,-1)
weighted=(1-p1)*xL+p1*yL,(1-p0)*xH+p0*yH
assert F(86110,10**7)<weighted[0]<weighted[1]<F(86111,10**7)
assert lo-weighted[1]>F(11,10**7)
eps=F(1,10**22); delta=600*43**4*21*eps
assert 196*delta<F(1,10**9)
print("PASS paired original contact",float(lo),float(hi),"pair flip probability",float(p0),float(p1),"weighted within-contact",*[float(a) for a in weighted])

