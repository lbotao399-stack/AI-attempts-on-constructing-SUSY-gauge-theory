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


from itertools import product
N=6
def z(x,dir,k):
 q=list(x);q[dir]=(q[dir]+k)%N;return tuple(q)
x0=(2,0,0,0);r=1;i=1
leaves=[(0,1),(i,1),(0,-1),(i,-1)]
target=(z(x0,0,-2),i)
def sup(a,j):
 w=leaves[j:]+leaves[:j]; res=[]
 for d,s in w:
  if s<0:a=z(a,d,s);res.append((a,d))
  else:res.append((a,d));a=z(a,d,s)
 return res
hits=[]
for a in product(range(N),repeat=4):
 if a[0] not in (r,r+1):continue
 for j in range(4):
  if target in sup(a,j):hits.append((a,j))
z0=z(x0,0,-1); assert hits==[(z0,1),(z(z0,i,1),2)]

print('native backward endpoint incidences',hits)
# For q = V U^-1 or U^-1 V differentiating previous U changes
# q by -e_a on appropriate side. Test noncommuting exact quaternions.
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,s):return tuple(a*s for a in x)
def mul(q,r):
 a,x,y,z=q;b,p,v,w=r
 return (a*b-x*p-y*v-z*w,a*p+b*x+y*w-z*v,a*v+b*y+z*p-x*w,a*w+b*z+x*v-y*p)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
U=(Q(3,5),Q(4,5),0,0);V=(Q(5,13),0,Q(12,13),0)
qL=mul(V,inv(U));qR=mul(inv(U),V)
assert qL!=qR
for a in range(1,4):
 e=tuple(Q(j==a)for j in range(4))
 l=mul(qL,scale(e,-1));rr=mul(scale(e,-1),qR)
 assert l[0]==qL[a] and rr[0]==qR[a]
print('actual backward scalar kernel derivatives +beta times the imaginary quaternion component')
j=2; beta=8;k=Q(1,8)
source_amp2=Q(1,4*beta**2)/(2*k)
assert source_amp2*j*(j+2)==Q(1,8)
assert source_amp2*(j*(j+2))**2==1
print('native one-leaf color-singlet CAR pulled-back normalized norms:',Q(1,8),1)
