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


from itertools import combinations
def bounds(masked_n):
 ans=[]
 for n in masked_n:
  a=cutoff(Q(8),n=n); w=char_coeff(Q(8),n)
  assert a[1]<0
  lo,hi=-a[1]/w[1],-a[0]/w[0]
  den=10**16
  mid=Q((lo*den).__floor__(),den)
  assert mid<=lo<=hi<mid+Q(1,den)
  ans.append((mid+Q(1,2*den),Q(1,2*den)))
 return ans
def maxbox(w,lo,hi,s):
 x=list(lo);rem=s-sum(x); assert 0<=rem<=sum(h-l for l,h in zip(lo,hi))
 alpha=min(w)
 for i in sorted(range(len(w)),key=lambda i:-w[i]):
  g=min(rem,hi[i]-lo[i]); x[i]+=g;rem-=g;alpha=w[i]
  if not rem:break
 U=sum(a*b for a,b in zip(w,x))
 dual=alpha*s+sum(max((a-alpha)*l,(a-alpha)*h) for a,l,h in zip(w,lo,hi))
 assert U==dual and sum(x)==s
 return U,x,alpha
def interval(w,err,caps,known,s=Q(0)):
 lo=[known.get(i,-u)for i,u in enumerate(caps)]
 hi=[known.get(i,u)for i,u in enumerate(caps)]
 err0=sum(e*max(abs(l),abs(h))for e,l,h in zip(err,lo,hi))
 m,x,a=maxbox(w,lo,hi,s)
 neg,y,b=maxbox([-k for k in w],lo,hi,s)
 return -neg-err0,m+err0,x,y,a,b
def replay(ns,actual,caps,k_expected):
 wb=bounds(ns);w,err=zip(*wb)
 for k in range(len(ns)+1):
  found=[]
  for ids in combinations(range(len(ns)),k):
   lo,hi,*cert=interval(w,err,caps,{i:actual[i]for i in ids})
   print('n',ns,'queried',[ns[i]for i in ids],'outward interval',[float(lo),float(hi)])
   if lo>0 or hi<0:found.append(ids)
   else: assert lo+Q(1,10**14)<0<hi-Q(1,10**14)
  if found:
   assert k==k_expected
   print('minimal',k,[[ns[i]for i in ids]for ids in found]);return
 assert False

ns=[2,4,3]
ww,ee=zip(*bounds(ns)); d=Q(1,3)
g1=ww[1]-ww[0];g2=ww[2]-ww[1]; D=g1+g2
assert g2>g1>sum(ee)*2
def robust_width(i,h):
 a=[d]*3;a[i]=h
 u,*_=maxbox(ww,[-v for v in a],a,Q(0))
 return 2*u
for h in (Q(0),Q(1,100),Q(1,10)):
 b=[robust_width(i,h)for i in range(3)]
 assert b==[2*(g2*d+g1*h),2*D*d,2*(g1*d+g2*h)]
 assert b[2]<min(b[:2])
 print('h=',str(h),'minimax widths',[float(x)for x in b],'choose n3')
x=(Q(1,10),Q(-1,5),Q(1,10))
v=sum(a*b for a,b in zip(ww,x))
coef=sum(d*a for a in ee)
for tail in (Q(0),Q(1,10000),Q(1,2000),Q(1,1000)):
 h=(v-tail-coef)/D
 print('tail',float(tail),'numerical centered precision threshold',float(h),'adversarial receipt threshold',float(h/2))
 if h>0:
  assert 2*h < d+x[1]  # remaining negative bin can realize worst error
