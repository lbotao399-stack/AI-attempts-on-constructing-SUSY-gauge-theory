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


def mul(a,b): assert a[0]>=0 and b[0]>=0;return a[0]*b[0],a[1]*b[1]
def ratio(a,b):return a[0]/b[1],a[1]/b[0]
def powi(a,n):return a[0]**n,a[1]**n
L=[tuple(v/(n+1) for v in cutoff(Q(8),n=n)) for n in range(7)]
J=bess(1,Q(8)); lam=[ratio(bess(n+1,Q(8)),J) for n in range(4)]
assert lam[1][0]>lam[2][1] and lam[2][0]>lam[3][1]
d=mul((-L[3][1],-L[3][0]),powi(lam[1],3))
even2=-L[2][1],-L[2][0];even4=-L[4][1],-L[4][0]
e4=expint(Q(4)); tail=lambda n:2/(8*pi[0]*e4[0]*(n+1))
assert 0<L[0][0] and 0<L[1][0] and 0<L[6][0]
assert max(even2[1],even4[1],tail(8),tail(5)*lam[1][1]**3)<d[0]
print('negative extremum magnitude bare Gauss projected normalized unmarked base:',show(d))
print('n=2 screened alternative:',show(even2),'difference:',show((d[0]-even2[1],d[1]-even2[0])))
print('all even n>=8 bound',show((Q(0),tail(8))),'all odd n>=5 bound',show((Q(0),tail(5)*lam[1][1]**3)))
print('if masked mass also normalized:',show(ratio(d,L[0])))
print('if each original Wilson factor mass normalized:',show(ratio(d,char_coeff(Q(8),0))))
