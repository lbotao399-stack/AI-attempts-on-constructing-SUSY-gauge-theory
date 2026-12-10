"""Finite exact checks; not a simulation of the Wilson thermal law."""
from fractions import Fraction as Q
from math import comb
from random import Random
from itertools import product
rr=Random(12100)
q=Q(88,100); a=1-q*q
assert 4*(3-2*q*q)**2 < (Q(63,2)*a-q)**2*a and Q(63,2)*a-q>0
assert 2*4*q*Q(428,1000)==Q(301312,100000)>3
c=Q(3,10)*(4/Q(95,100))**2
assert 1+c/4<Q(234,100) and 42+c*Q(483,4)<687
assert Q(16,100)/2+Q(21,2)*Q(24,1000)==Q(332,1000)
assert 4*Q(332,1000)/Q(95,100)<Q(14,10)
assert Q(1,2)+Q(14,10)**2/(24*(1-Q(14,10)**2/30))<Q(60,100)
assert Q(234,100)*Q(60,100)/(4*Q(27,100)*Q(39,10))<Q(34,100)
assert Q(34,100)+Q(687,4000)/Q(27,100)<Q(99,100)

# Two independent Taylor germs of an explicitly integrated complex Wilson symbol:
# basis (1,1/pi). Compare the closed H to the R120 true moment formula H''=L.
T=42
zero=lambda:[Q(0)]*T
def add(*p):return [sum(t) for t in zip(*p)]
def times(c,p):return [c*t for t in p]
def mul(p,v):return [sum(p[i]*v[k-i] for i in range(k+1)) for k in range(T)]
def diff(p):return [Q(i)*p[i] for i in range(1,T)]+[Q(0)]
one=zero();one[0]=1
z=zero();z[1]=1
asin=zero();sqrt=zero();sqrt[0]=1
for h in range(T):
    if 2*h+1<T:asin[2*h+1]=Q(comb(2*h,h),4**h*(2*h+1))
    if 0<2*h<T:sqrt[2*h]=Q(-comb(2*h,h),4**h*(2*h-1))
h0=add(sqrt,times(-1,one),times(2,mul(z,asin)))
h1=add(times(2,mul(asin,sqrt)),times(2,mul(z,mul(asin,asin))),times(-2,z))
# m_0=3, m_2=5, m_(2h+2)/m_(2h)=(2h+5)(2h+1)^2/(2h+3);
# m_(2h+1)*pi=4^(h+1)(h+2)(h!)^2.
from math import factorial
m=Q(3)
for k in range(T-2):
    d0=diff(diff(h0))[k]*factorial(k)
    d1=diff(diff(h1))[k]*factorial(k)
    if k%2==0:
        assert d0==m and d1==0
        m*=Q((k+5)*(k+1)**2,k+3)
    else:
        n=(k-1)//2
        assert d0==0 and d1==4**(n+1)*(n+2)*factorial(n)**2

# Adjacent SU(2) characters, exact two-mode curvature at n=1,2, and all actual
# finite spin changes versus the beta-independent p / degree bookkeeping.
def phi(n,x):
    s,t=Q(1),2*x
    if n==1:return s
    for _ in range(2,n):s,t=t,2*x*t-s
    return t/n
for k in range(1,41):
    u=Q(k,20);x=1-u*u/2
    assert 1-phi(2,x)==u*u/2
    assert all(abs(phi(n,x))<=1 for n in range(1,35))
p=lambda j,d:4*j*d+2*d*d+3*d
gaps=0
for n,d in product(range(1,43),range(7)):
    j=Q(n-1,2)
    for m in range(max(1,n-2*d),n+2*d+1):
        assert abs(m*m-n*n)<=2*p(j,d)
        gaps+=1
prices=0
for j,a,b in product([Q(i,2) for i in range(21)],range(8),range(9)):
    D=a+b
    assert p(j,b)+p(j+b,a)==p(j,D)
    assert p(j,D)/2+Q(21,2)*p(j+b,a)<=4*j*(Q(D,2)+Q(21,2)*a)+D**2+42*D*a+Q(3*D,2)+Q(63,2)*a
    assert D**2+42*D*a+c*(Q(D,2)+Q(21,2)*a)**2<=Q(234,100)*D**2+687*D*a
    prices+=1

# Arbitrarily nonmonotone two-stage log envelopes, no factor for dimension.
# Use independent signed rational norm-one band maps (Givens rotations),
# weights in arbitrary order, complex phase surrogates ±1. Exact contraction.
def rot(a,first):
    b=a[:]
    for h in range(first,len(a)-1,2):
        s=rr.choice([-1,1])
        b[h]=(3*a[h]+4*s*a[h+1])/5
        b[h+1]=(-4*s*a[h]+3*a[h+1])/5
    return b
def apply(x,first,h):
    r=rot([t/y for t,y in zip(x,h)],first)
    return [y*t for t,y in zip(r,h)]
def wback(w,first,h):
    ans=[]
    for j in range(len(h)):
        k=j+(1 if (j-first)%2==0 else -1)
        reaches=[j]+([k] if k>=first and j>=first and k<len(h) else [])
        ans.append(max(w[i]*(h[i]/h[j])**2 for i in reaches))
    return ans
for _ in range(150):
    n=rr.randrange(6,18)
    mk=lambda:[Q(rr.choice([-1,1])*rr.randrange(1,12),rr.randrange(1,8)) for i in range(n)]
    x,h,k,w=mk(),mk(),mk(),[abs(z) for z in mk()]
    y=apply(apply(x,1,k),0,h)
    env=wback(wback(w,0,h),1,k)
    assert sum(v*t*t for v,t in zip(w,y))<=sum(v*t*t for v,t in zip(env,x))
print(f'PASS: 40 exact Taylor order pairs; {gaps} SU(2) spin gaps; {prices} joint prices; 150 nonmonotone two-stage envelopes; 40 fundamental exact mass identities; rational calendar gates')
