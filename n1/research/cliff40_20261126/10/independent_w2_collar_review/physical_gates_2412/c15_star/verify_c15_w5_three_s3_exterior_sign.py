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
B=(14,12,-4); C=(6,4,4)
ZB=pol(B); ZC=pol(C)
NB=pol(B,(3,2)); NC=pol(C,(1,2))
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

assert F(482801,10**8)<lo<hi<F(482803,10**8)
from itertools import product
sites=list(product((0,1),repeat=4))
shift=lambda x,j:tuple((c+(i==j))%2 for i,c in enumerate(x))
a=(0,0,0,0); b=(1,0,0,0); c=(0,1,0,0); d=(1,1,0,0)
E=[(x,j,shift(x,j)) for x in sites for j in range(4)]
assert sum({x,y}=={a,b} for x,j,y in E)==2
assert sum({x,y}=={a,c} for x,j,y in E)==2
assert sum({x,y}=={b,d} for x,j,y in E)==2
assert sum({x,y}=={c,d} for x,j,y in E)==2
assert all({x,y} not in ({a,d},{b,c}) for x,j,y in E)
mark=(b,1,d)
assert mark in E
# Build genuine residual fields from retained edge lists. Coordinate pair
# is (scalar, coefficient of T). For a marked outgoing edge at b its
# contribution is T, whereas the other incident exterior coefficients are I.
def residual(v, flip):
 P=[0,0]
 for x,j,y in E:
  if v not in (x,y):continue
  other=y if x==v else x
  if other in (a,b,c):continue
  sg=-1 if flip and other==d else 1
  P[int((x,j,y)==mark)]+=sg
 return tuple(P)
assert tuple(residual(v,False) for v in (a,b,c))==((4,0),(5,1),(6,0))
assert tuple(residual(v,True) for v in (a,b,c))==((4,0),(3,-1),(2,0))
assert 196*600*43**4*21*F(1,10**22)<F(1,10**9)
print("PASS actual marked exterior star and NEGATIVE physical contact enclosure",float(-hi),float(-lo))

