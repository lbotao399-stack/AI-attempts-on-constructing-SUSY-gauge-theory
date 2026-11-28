from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
from math import factorial
top_pre=Path('ifleft-right-island-custody/check.py')
s=top_pre.read_text()
exec(s[:s.index('I=[(')])
from fractions import Fraction as Q
from math import factorial as f
p1=(5,3,4,3);x=(5,4,3,3);p2=(5,5,2,3)
ev=sorted(set(nb(x))&Yr)
assert len(ev)==5
prim=sorted(co(x,v) for v in set(nb(x))-set(ev))
assert prim==[(1,0),(1,1),(1,1)]
expected={(4,4,3,3):(3,None,0),(5,4,2,3):(6,p2,0),(5,4,3,2):(7,None,0),(5,3,3,3):(6,p1,0),(5,4,3,4):(7,None,-1)}
assert set(ev)==set(expected)
for y,(b,q0,d0) in expected.items():
 assert co(y,x)==(1,0)
 assert (set(nb(y))&(R|P))-{x}==({q0} if q0 else set())
 assert mm([co(y,z)for z in nb(y) if z not in (x,q0)])[:2]==[b,d0]
D=5; N=10**50; idx=(0,0,0,0)
rho=Q(1,250);h=rho*rho/2
def quant(x):return Q(x.numerator*N//x.denominator,N)
def suma(A):return sum(map(abs,A.values()),Q(0))
class P:
 def __init__(self,C=0,e=0):
  C=C if isinstance(C,dict) else {idx:Q(C)}
  self.c={}; self.e=Q(e)
  for a,b in C.items():
   z=quant(b); self.e+=abs(b-z)
   if z:self.c[a]=z
 def add(p,q):
  w=dict(p.c)
  for k,v in q.c.items():w[k]=w.get(k,Q(0))+v
  return P(w,p.e+q.e)
 def __add__(p,q):return p.add(q if isinstance(q,P) else P(q))
 __radd__=__add__
 def __mul__(p,q):
  if not isinstance(q,P):q=P(q)
  w={};tail=Q(0)
  for a,b in p.c.items():
   for j,k in q.c.items():
    e=tuple(i+l for i,l in zip(a,j));z=b*k
    if sum(e)>D:tail+=abs(z)
    else:w[e]=w.get(e,Q(0))+z
  return P(w,tail+p.e*suma(q.c)+q.e*suma(p.c)+p.e*q.e)
 __rmul__=__mul__
 def __neg__(p):return p*Q(-1)
 def __sub__(p,q):return p+(-q)
 def __rsub__(p,q):return (-p)+q
V=[P({tuple(int(i==j)for i in range(4)):Q(1)})for j in range(4)]
u=1-h*V[0]; w=[rho*a for a in V[1:]]
def Fd(q,j):
 def term(n):return q**n/Q(4**(n+j)*f(n)*f(n+j+1))
 low=sum(term(n)for n in range(41))
 assert q/Q(4*42*(42+j+1))<Q(1,2)
 hi=low+2*term(41)
 return P((low+hi)/2,(hi-low)/2)
def Fpoly(q0,delta,j):
 res=P()
 for r in range(D,-1,-1):res=res*delta+Fd(q0,j+r)*Q(1,f(r))
 # absolute Taylor remainder on q in [0,64] and |delta pointwise| <= sup norm
 a=suma(delta.c)+delta.e
 res.e+=Q(3000,4**(j+D+1)*f(j+D+2)*f(D+1))*a**(D+1)
 return res
def Ep(t):
 res=P()
 for r in range(D,-1,-1):res=res*t+Q(1,f(r))
 res.e+=Q(2,f(D+1))*(3*h)**(D+1)
 return res
def jd(a,b): # positive raw 0,k,s,ks jets
 z,k,s,m=a; x,y,u,v=b
 return z*x,k*x+z*y,s*x+z*u,m*x+s*y+k*u+z*v
# Moment E[Y0^m Y1^i Y2^j Y3^k] under normalized cap.
# sqrt(1-t/2) approximate from Taylor with negative coefficients, positive remainder.
def radial(n):
 term=Q(1);z=Q(1,1)/Q(n+Q(3,2));coef=Q(1)
 for j in range(1,10):
  coef*= -Q(Q(1,2)-(j-1),j)*h/2
  z+=coef/Q(n+j+Q(3,2))
 assert coef<0
 return z-abs(coef)*h/(2-h)/Q(n+10+Q(3,2)),z
def oddprod(a):
 z=1
 for j in range(1,a+1,2):z*=j
 return z
mom={}
def M(alpha):
 if alpha in mom:return mom[alpha]
 g=alpha[1:]
 if any(i%2 for i in g):return Q(0),Q(0)
 from math import comb,prod
 b=sum(g)//2
 acc=(Q(0),Q(0))
 for j in range(b+1):
  c=Q(comb(b,j)*2**(b-j)*(-1)**j)*h**(b+j)
  acc=a(acc,scalar(radial(sum((alpha[0],b,j))),c))
 r=Q(prod(oddprod(i-1) for i in g),oddprod(2*b+1))/rho**(2*b)
 mom[alpha]=scalar(d(acc,radial(0)),r)
 return mom[alpha]
def avg(p):
 out=(-p.e,p.e)
 for i,z in p.c.items():out=a(out,scalar(M(i),z))
 return out
def portal(pin,outside,drop_portal_thermal=False):
 assert len(pin)==len(outside)==4 and all(sum(y*y for y in a)==1 for a in [pin,outside])
 zp=Ep(-3*h*V[0]); ap=2*w[2];bp=3*u
 jet=zp,zp*bp,zp*ap,zp*(1+bp)*ap
 for y,(b,q0,marked) in expected.items():
  p=pin if q0==p1 else outside if q0==p2 else (Q(0),)*4
  A=[b+p[0],*p[1:]]
  q0=1+sum(j*j for j in A)+2*A[0]
  delta=-2*A[0]*h*V[0]+sum(2*j*k for j,k in zip(A[1:],w))
  F0=Fpoly(q0,delta,0); F1=Fpoly(q0,delta,1);q=q0+delta; F2=Fpoly(q0,delta,2)
  gs=2*marked*w[2]
  jet=jd(jet,(F0,P(0) if (drop_portal_thermal and y==yR) else 2*q*F1,gs*F1,2*gs*(F1+q*F2)))
 return tuple(map(avg,jet))
def rat(y):return [str(-Q(up(-y[0]))),up(y[1])]
if len(sys.argv)==9: P1,Q2=[tuple(map(Q,sys.argv[i:i+4]))for i in [1,5]]
else:
 assert len(sys.argv)==1
 P1=(Q(9,41),0,0,Q(40,41));Q2=(Q(3,5),0,Q(4,5),0)
j=portal(P1,Q2);z,k,s,m0=j
assert z[0]>0
A=d(s,z);B=d(k,z);C=sub(d(m0,z),m(A,B))
if len(sys.argv)==1:
 assert A[0]>0 and C[0]>0
 # reflect both boundary directions in source plane, and rotate second boundary
 # from y to x (outside field remains orthogonal to source)
 c0=portal((P1[0],0,0,-P1[3]),(Q2[0],Q2[2],0,0))
 for i,(l,r) in enumerate(zip(j,c0)):
  r=scalar(r,-1 if i>=2 else 1)
  assert max(l[0],r[0])<=min(l[1],r[1])
drop=portal(P1,Q2,True)
diffK=sub(k,drop[1]);diffM=sub(m0,drop[3]);assert diffK[0]>0
if len(sys.argv)==1:assert diffM[0]>0
print(json.dumps(dict(portal_only_K_M_contribution=[rat(diffK),rat(diffM)],scope='native right one-odd cap and all five incident even spins; keeps physical p1 and right exterior q=(5,5,2,3) as arguments; raw jets divided by exp(3) and native cap Haar mass (both common constant)',pin=list(map(str,P1)),outside=list(map(str,Q2)),scaled_raw=[rat(x)for x in j],B_A_D=[rat(x)for x in [B,A,C]],full_exterior_integrated=False,sha={str(x.relative_to(Path.cwd())if x.is_absolute()else x):sha256(x.read_bytes()).hexdigest()for x in [Path(__file__),top_pre,Path('native48_orbit_shell_sixth_halves.json')]}),indent=2))
