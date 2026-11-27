from math import factorial as f, comb
from fractions import Fraction as Q
def tails(L,u=Q(36)):
 n=L+1;x=u/4
 t0=x**n/Q(f(n)*f(n+1))/(1-x/Q((n+1)*(n+2)))
 t1=2*n*x**(n-1)/Q(4*f(n)*f(n+1))/(1-x/Q(n*(n+2)))
 return t0,t1
L=12;t0,t1=tails(L);t=max(t0,6*t1)
assert 2*t<Q(43,10**9)
for m in range(8,14):
 t0m,t1m=tails(m)
 print("degree",m,"uniform two-leaf relative Jordan error",float(2*max(t0m,6*t1m)))
# Exact native flat leaf at h=k=I; bound dimensionless directed source moment.
lo=2*sum(Q(1,3)**(2*j+1)/(2*j+1) for j in range(24))
hi=lo+2*Q(1,3)**49/(49*(1-Q(1,9)))
ulo,uhi=50*lo*lo,50*hi*hi
def poly(u):
 z=sum(u**n/Q(4**n*f(n)*f(n+1)) for n in range(L+1))
 U=sum(2*n*u**(n-1)/Q(4**n*f(n)*f(n+1)) for n in range(1,L+1))
 return z,U
z0,a=poly(ulo);z1,b=poly(uhi);r0,r1=tails(L,uhi)
v0=-7*hi*(b+r1)/z0;v1=-7*lo*a/(z1+r0)
assert -Q(708,1000)<v0<v1<-Q(706,1000)
def hcount(deg):
 return sum((j+1)**2 for j in range(deg+1))
d=4*L
# Each leaf degree at most 2L in each root: two leaves => 4L.
assert hcount(d)==40425 and hcount(d)**2==1634180625
assert comb(d+4,4)==270725
print("PASS exact root/leaf degree and signed remainder budget; true leaf σ range",float(v0),float(v1))

