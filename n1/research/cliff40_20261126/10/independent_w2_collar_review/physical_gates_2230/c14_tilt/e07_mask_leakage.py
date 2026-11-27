from fractions import Fraction as Q
from math import factorial, comb, isqrt
from decimal import Decimal as D, localcontext

def expint(x,N=256):
 a=Q(1);s=a
 for k in range(1,N+1):
  a*=x/k;s+=a
 assert x<N+2
 return s,s+a*x/(N+1)/(1-x/(N+2))
def bess(n,x,N=256):
 a=(x/2)**n/factorial(n);s=a
 for k in range(1,N+1):
  a*=x*x/(4*k*(k+n));s+=a
 return s,s+a*x*x/(4*(N+1)*(N+1+n))/(1-x*x/(4*(N+2)*(N+2+n)))
def atn(a,N=100):
 k=sum(((-1)**j)*a**(2*j+1)/(2*j+1) for j in range(N))
 l=k+a**(2*N+1)/(2*N+1)
 return min(k,l),max(k,l)
a,b=atn(Q(1,5));c,d=atn(Q(1,239)); pi=16*a-4*d,16*b-4*c
p=10**65; q=isqrt(3*p*p); root=Q(q,p),Q(q+1,p)
r=root[0]/pi[1],root[1]/pi[0]
def char_coeff(beta,n):
 e=expint(beta); a,b=bess(n+1,beta)
 return 2*(n+1)*a/(beta*e[1]),2*(n+1)*b/(beta*e[0])
def sincomb(m):
 # sin(m*pi/3)=(0,1,1,0,-1,-1)[m mod 6]*sqrt(3)/2.
 return (0,1,1,0,-1,-1)[m%6]
def J(m):
 # Integral over pi/3<=theta<=pi of cos(m theta), divided by pi.
 return (Q(2,3),Q(0)) if m==0 else (Q(0),Q(-sincomb(m),2*m))
def u(k,n):
 # cos^k theta cos(n theta)/pi on pi/3..pi.
 parts=[J(k-2*j+t*n) for j in range(k+1) for t in (-1,1)]
 return tuple(sum(comb(k,i//2)*z[ix] for i,z in enumerate(parts))/2**(k+1) for ix in (0,1))
def cutoff(beta,N=180,n=4):
 # Coeff spin2 of e^{beta(w-1)} 1_{w<=1/2} is
 # e^-beta / pi integral e^(beta cos theta) [cos(4 theta)-cos(6 theta)] dtheta.
 a,b,t=Q(0),Q(0),Q(1)
 for k in range(N+1):
  if k:t*=beta/k
  c,d=u(k,n);e,f=u(k,n+2); a+=t*(c-e); b+=t*(d-f)
 eb=expint(beta)
 rem=2*t*beta/(N+1)/(1-beta/(N+2))/eb[0]
 vals=[(a+b*x)/e for x in r for e in eb]
 return min(vals)-rem,max(vals)+rem
def show(a):
 with localcontext() as c:
  c.prec=25
  return [str(D(x.numerator)/D(x.denominator)) for x in a]


def interval_prod(x,y):
 u=[a*b for a in x for b in y];return min(u),max(u)
def dif(x,y):return x[0]-y[1],x[1]-y[0]
def ratio(x,y):return x[0]/y[1],x[1]/y[0]
def recip(x):return 1/x[1],1/x[0]
N=char_coeff(Q(8),0); F=cutoff(Q(8),n=0)
oldM=dif(N,interval_prod(recip(expint(Q(1))),char_coeff(Q(15,2),0)))
oldR=dif(F,interval_prod(recip(expint(Q(1))),cutoff(Q(15,2),n=0)))
print("historical positive soft: total",show(oldM),"captured target",show(oldR),"target recall",show(ratio(oldR,F)),"outside leakage fraction",show(dif((Q(1),Q(1)),ratio(oldR,oldM))))
lo,hi=Q("1.79318453435"),Q("1.79318453437")
m=lambda d: interval_prod(recip(expint(2*d)),char_coeff(Q(8)-d,0))
assert m(lo)[0]>F[1] and m(hi)[1]<F[0]
probs=[ratio(cutoff(Q(8)-d,n=0),char_coeff(Q(8)-d,0)) for d in (lo,hi)]
pr=probs[0][0],probs[1][1]
print("optimized delta encloses",show((lo,hi)))
print("equal-mass optimal exponential control target recall",show(pr), "outside leakage fraction",show(dif((Q(1),Q(1)),pr)))
print("equal-mass optimal exponential target overlap",show(interval_prod(F,pr)), "absolute leakage",show(interval_prod(F,dif((Q(1),Q(1)),pr))))
print("old equal-mass scaled target overlap",show(interval_prod(F,ratio(oldR,oldM))))
