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

L=[tuple(v/(n+1) for v in cutoff(Q(8),n=n)) for n in range(5)]
d=(-L[3][1],-L[3][0]); mass=L[0]
assert Q(".00032189585444")<d[0]<=d[1]<Q(".00032189585446")
e4=expint(Q(4)); tail=2/(8*pi[0]*e4[0]*6)
assert tail<d[0]
assert all(max(abs(v) for v in L[i])<d[0] for i in (2,4))
k=Q("0.00025")
assert max(abs(x-k) for x in L[1])<d[0]
assert mass[0]>4*k
print("hard beta8 mu0",show(mass))
print("checked n0..4", [show(v) for v in L])
print("n>=5 absolute eig bound",show((Q(0),tail)))
print("exact best operator error",show(d))
print("best error target-unit-mass",show((d[0]/mass[1],d[1]/mass[0])))
Z=char_coeff(Q(8),0)
print("best error original-W-normalized",show((d[0]/Z[1],d[1]/Z[0])))
print("exact best uniform pointwise error",show((1/(2*e4[1]),1/(2*e4[0]))))
# fixed-mass feasible G = mass + .0005 chi1, L1 by triangle inequality.
print("L1 certified lower raw / simple upper from zero",show((d[0],mass[1])))
# Fixed-mass dual: psi=chi3/4+chi4/10 lies in [-1/2,3/2].
# Its lower bound factors as (w+1)(8w^3+2w²-8w+3)/5.
# For w<0 last cubic >=3; 0<=w<=1/4 bound 3-8w>=1;
# w>=1/4 use max_{[0,1]}8(w-w^3)=16/(3sqrt3)<25/8.
assert Q(256,27)<Q(625,64)
lb=(d[0]-L[4][1]/2,d[1]-L[4][0]/2)
print("fixed mass stronger certified L1 lower",show(lb))
print("fixed mass target-unit-normalized L1 lower",show((lb[0]/mass[1],lb[1]/mass[0])))
