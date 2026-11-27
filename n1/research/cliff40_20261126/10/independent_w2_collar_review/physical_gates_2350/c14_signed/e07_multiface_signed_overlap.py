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


rr={}
for n in (0,1,2,4):
 c=cutoff(Q(8),n=n); w=char_coeff(Q(8),n)
 if n in (0,1):
  assert c[0]>0;rr[n]=(Q(0),Q(0))
 else:
  assert c[1]<0;rr[n]=(-c[1]/w[1],-c[0]/w[0])
d=(rr[4][0]-rr[2][1],rr[4][1]-rr[2][0])
assert Q('.00140945949059')<d[0]/4<=d[1]/4<Q('.00140945949060')
a=(1,1,1,1)
B=((1,1,-1,1),(1,-1,1,1))
for b in B:
 assert sum(b)==2 and sum(b[:3])==1 and b[1]+b[2]==0
 assert sum(t*t for t in b)==4
 print('n0, n2, n4, odd signed coefficients /4:',[str(Q(t,4))for t in b])
print('certified sharp phase-mixed bound',show((d[0]/4,d[1]/4)))
print('unstratified repair CS',show(((rr[2][0]+rr[4][0])/4,(rr[2][1]+rr[4][1])/4)))
