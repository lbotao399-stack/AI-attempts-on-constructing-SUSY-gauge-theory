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



def rat(a,b):return a[0]/b[1],a[1]/b[0]

from math import isqrt
W=char_coeff(Q(8),0)
c1=Q('2.266'); c2=Q('11.101')
assert c1**2>Q("5.13377653399708") and c2**2>Q("123.2106368159299")
ls=1+c1; us=1+c1+Q(2,16)*(c1+c2)
tol=Q(1,4000);margin=Q(1,2000);eps=Q(1,10**6)
assert tol+eps<margin
for N,J in ((24,30),(32,46),(44,74),(64,127)):
 n=N+1; L=n//5
 u=rat(bess(L+1,Q(8)),bess(1,Q(8)))
 q=rat(bess(n+1,Q(8)),bess(1,Q(8)))
 assert q[1]*expint(Q(J),512)[1]<1
 D=2*u[1]**2/(8*pi[0]*expint(Q(4))[0]*(n+1)*W[0])
 lim=tol*6*J/D
 def floor2(x):
  k=isqrt(x.numerator*10**4//x.denominator)
  assert Q(k,100)**2<=x
  return k/100
 print('N',N,'allowed L*R max',float(lim),'symmetric gradient maxima',floor2(lim),
 'uniform primitive cap',floor2(lim/(ls*us)))

# This is certificate arithmetic only; producer must separately authenticate all bounds.
def check_arm(raw,N,J,D,margin,coeff_e,center_neutral):
    a=[Q(x) for x in raw]
    if len(a)!=8 or min(a)<0 or min(margin,coeff_e)<0:raise ValueError("invalid interval input")
    b1,b2=(Q('2.266'),Q('11.101')) if center_neutral else (Q('2.377'),Q('11.560'))
    L=a[0]+b1*a[1]
    R=a[2]+b1*a[3]+(b1*(a[4]+a[6])+b2*(a[5]+a[7]))/16
    tail=D*L*R/(6*J)
    return L,R,tail,margin>coeff_e+tail
