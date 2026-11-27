from fractions import Fraction as F
from math import factorial
def verify_nodes(ab, weights, uu, cs, ss, cc, dd, zg):
 eps=F(2,10**14)
 loglo=2*sum(F(1,3)**(2*k+1)/(2*k+1) for k in range(30))
 loghi=loglo+2*F(1,3)**61/(61*(1-F(1,9)))
 assert F(float(zg))-eps/100 < loglo < loghi < F(float(zg))+eps/100
 N=len(ab)
 # P_N(x) exact power coefficients
 coef=[F(0)]*(N+1)
 for k in range(N//2+1):
  coef[N-2*k]=F((-1)**k*factorial(2*N-2*k),2**N*factorial(k)*factorial(N-k)*factorial(N-2*k))
 def p(x):
  a=F(0)
  for c in reversed(coef): a=a*x+c
  return a
 d=[(j+1)*coef[j+1] for j in range(N)]
 def bounds(lo,hi):
  a=b=F(0)
  for c in reversed(d):
   MM=[a*lo,a*hi,b*lo,b*hi]; a=min(MM)+c;b=max(MM)+c
  return a,b
 prev=-1
 for i,(a,w,u) in enumerate(zip(ab,weights,uu)):
  x=F(float(a)); width=F(1,10**14)
  lo=x-width; hi=x+width
  assert prev<lo<hi<1 and p(lo)*p(hi)<0
  prev=hi
  for _ in range(50):
   m=(lo+hi)/2
   if p(lo)*p(m)<0: hi=m
   else: lo=m
  q,r=bounds(lo,hi)
  assert q*r>0
  s,t=min(abs(q),abs(r)),max(abs(q),abs(r))
  g,h=(1-max(lo*lo,hi*hi)),(1-min(lo*lo,hi*hi))
  assert g>0 and F(float(w))-eps<1/(h*t*t)<1/(g*s*s)<F(float(w))+eps
  for v, v0,v1 in ((u,(1+lo)/2,(1+hi)/2),(1-u,(1-hi)/2,(1-lo)/2)):
   import numpy as np
   rr=F(float(np.sqrt(v)))
   assert 0<rr-eps and (rr-eps)**2<v0<v1<(rr+eps)**2
 # Machin identity and alternating arctan expansions
 def arc(k):
  x=F(1,k); v=sum((-1)**n*x**(2*n+1)/(2*n+1) for n in range(30))
  return v,v+x**61/61
 p,q=arc(5); r,s=arc(239)
 pl=16*p-4*s; ph=16*q-4*r
 def angle_check(cosines,sines):
  for i,(c,s) in enumerate(zip(cosines,sines)):
   l=2*i*pl/len(cosines); u=2*i*ph/len(cosines)
   a=F(int((l+u)/2*2**60),2**60)
   diff=max(abs(a-l),abs(a-u))
   assert abs(a)<7
   cb=sum((-1)**n*a**(2*n)/factorial(2*n) for n in range(31))
   sb=sum((-1)**n*a**(2*n+1)/factorial(2*n+1) for n in range(31))
   err=diff+F(7**62,factorial(62))
   assert abs(cb-F(float(c)))+err<eps
   assert abs(sb-F(float(s)))+err<eps
 angle_check(cs,ss); angle_check(cc,dd)
 print("PASS exact node, weight, cosine/sine and log2 enclosures")
import numpy as np
from fractions import Fraction as F
from math import factorial
from numpy.polynomial.legendre import leggauss
L=15; M=29; D=M+2*L+2
ng=(D//2+2)//2
nt=D+1; nv=2*L+3
z=np.log(2.)
ab,w=leggauss(ng); uu=(ab+1)/2; w=w/2
theta=np.arange(nt)*2*np.pi/nt
phi=np.arange(nv)*2*np.pi/nv
cs=np.cos(theta); ss=np.sin(theta); cc=np.cos(phi); dd=np.sin(phi)
verify_nodes(ab,w,uu,cs,ss,cc,dd,z)
s2=np.array([1/(factorial(n)*factorial(n+1)*4**n) for n in range(L+1)],dtype=float)
sU=np.array([2*(n+1)*s2[n+1] for n in range(L)],dtype=float)
ef=np.array([1/factorial(n) for n in range(M+1)],dtype=float)
def poly(x,c):
 v=np.full(x.shape,c[-1])
 for t in c[-2::-1]: v=v*x+t
 return v
total=np.zeros(4)
for i,u in enumerate(uu):
 x=(np.sqrt(u)*cs)[:,None,None]; y=(np.sqrt(u)*ss)[:,None,None]
 for j,v in enumerate(uu):
  k=(np.sqrt(v)*cs)[None,:,None]; l=(np.sqrt(v)*ss)[None,:,None]
  g=np.sqrt(1-u)*np.sqrt(1-v)
  q=x*k+y*l+g*cc[None,None,:]
  jq=y*k-x*l+g*dd[None,None,:]
  B=(22-16*x-8*(k-l)+4*(q+jq))*z*z
  C=(22-8*(x+y)-16*k+4*(q+jq))*z*z
  e=poly(4*z*(x+k),ef)
  zb=poly(B,s2); zc=poly(C,s2)
  nb=poly(B,sU)*z*(-4*k+1+2*q)
  nc=poly(C,sU)*z*(-4*x+1+2*q)
  total+=w[i]*w[j]*np.array([np.mean(e*zb*zc),np.mean(e*zb*nc),np.mean(e*nb*zc),np.mean(e*nb*nc)])
D,S,T,X=total
print("nodes",ng,nt,nv,nt*nt*nv*ng*ng)
# Coefficients are binary64 approximations within 2^-52 relative (checked).
for c,q in [(ef[i],F(1,factorial(i))) for i in range(M+1)] + [(s2[i],F(1,4**i*factorial(i)*factorial(i+1))) for i in range(L+1)] + [(sU[i],F(2*(i+1),4**(i+1)*factorial(i+1)*factorial(i+2))) for i in range(L)]:
 assert abs(F(float(c))-q)<=q*F(1,2**52)
et=F(6)**(M+1)/factorial(M+1)/(1-F(6,M+2))
n=L+1
zt=F(9)**n/(factorial(n)*factorial(n+1))/(1-F(9,(n+1)*(n+2)))
ut=F(2*n)*F(9)**(n-1)/(4*factorial(n)*factorial(n+1))/(1-F(9,n*(n+2)))
# No noise-energy approximation is needed: zg is certified directly.
tr=512**2*et+513*1025*max(zt,6*ut)
assert tr<F(1,1000)
E=F(12,1000)
d,s,t,x=map(lambda y:F(float(y)),total)
raw=d*x-s*t
e=E*(abs(d)+abs(s)+abs(t)+abs(x)+2*E)
assert raw < -e and d > E
lo=(raw-e)/(d-E)**2; hi=(raw+e)/(d+E)**2
assert -F(15,10000)<lo<hi<-F(1,10**5)
print("certified NEGATIVE",float(lo),float(hi),"exact truncation",float(tr))
print("raw",total,"diagnostic cov",(D*X-S*T)/(D*D))
from itertools import product
sites=list(product((0,1),repeat=4))
shift=lambda x,j:tuple((v+(k==j))%2 for k,v in enumerate(x))
a=(0,0,0,0); b=(1,0,0,0); c=(0,1,0,0); d=(1,1,0,0)
face={a,b,c,d}
flips={shift(v,j) for v in (b,c) for j in (2,3)}
assert len(flips)==4 and not flips & face
ext={v:0 for v in face}; internal=[]
for x,j in product(sites,range(4)):
 y=shift(x,j)
 if x in face and y in face:
    assert x not in flips and y not in flips
    internal.append((x,j,y))
 elif (x in face)!=(y in face):
    inside,outside=(x,y) if x in face else (y,x)
    ext[inside]+=(-1 if outside in flips else 1)
assert (ext[a],ext[b],ext[c],ext[d])==(4,-4,-4,4)
assert (a,1,c) in internal and (b,1,d) in internal and len(internal)==8
assert 196*600*43**4*21*F(1,10**22)<F(1,10**9)
print("PASS exact native counterfactual exterior incidence and nonflat transfer margin")

