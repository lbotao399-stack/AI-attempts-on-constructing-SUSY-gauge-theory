"""Exact rational actual shared even h5 at all |u|=.6; no native chain needed."""
from fractions import Fraction as Q
from math import factorial as f
from functools import lru_cache
def cv(a,b):
 z=[Q(0)]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):z[i+j]+=u*v
 return z
def od(x):
 r=1
 for i in range(1,x+1,2):r*=i
 return r
@lru_cache(None)
def B(n,m):
 return Q(2*f(2*n)*f(2*m+2),4**(n+m+1)*f(n)*f(m+1)*f(n+m+1))
@lru_cache(None)
def I(l):
 return [Q(4,5)**(l+2*j)/(2**j*f(j)*od(2*l+2*j+1)) for j in range(13)]
def calc(H,L):
 a=b=Q(0);p=sum(L)//2
 assert sum(L)%2==0
 z=cv(cv(I(L[0]),I(L[1])),I(L[2]))
 for n in range(25):
  s=H**(2*n)/f(2*n)
  for m,x in enumerate(z):
   w=s*x*B(n,m+p);a+=w;b+=2*(n+m+p)*w
 return a,b
H=Q(34,5);p0=H**50/f(50)
assert p0/(1-H*H/(51*52))<Q('1.413e-23')
assert 50*p0/(1-Q(52,50)*H*H/(51*52))<Q('7.068e-22')
for l in (0,1,2):
 j=13;x=Q(4,5);n=l+2*j
 z=x**n/(2**j*f(j)*od(2*l+2*j+1))
 q=x*x/((2*j+2)*(2*l+2*j+3))
 assert z/(1-q)<Q('3e-31') and n*z/(1-q*Q(n+2,n))<Q('8e-30')
def pad(r):
 return [(r[0]-Q('1e-20'),r[0]+Q('1e-20')),(r[1]-Q('1e-17'),r[1]+Q('1e-17'))]
def mul(a,b):
 z=[x*y for x in a for y in b];return min(z),max(z)
def sc(a,b):return mul(a,(b,b))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
pp,pm,mm=[pad(calc(y,(0,0,0))) for y in (H,Q(28,5),Q(22,5))]
OR=div(mul(pp[0],mm[0]),mul(pm[0],pm[0]))
lk=add(add(div(pp[1],pp[0]),div(mm[1],mm[0])),sc(div(pm[1],pm[0]),-2))
assert Q('1.0680717308707')<OR[0]<=OR[1]<Q('1.0680717308708')
for L,g in [((1,1,0),1),((1,1,2),6)]:
 a,b=pad(calc(H,L))
 v=sc(div(a,pp[0]),g)
 k=add(sc(div(b,pp[0]),g),sc(mul(v,div(pp[1],pp[0])),-1))
 print(L,[float(x) for x in v],[float(x) for x in k])
print('odds',list(map(float,OR)),'log kth derivative',list(map(float,lk)))
