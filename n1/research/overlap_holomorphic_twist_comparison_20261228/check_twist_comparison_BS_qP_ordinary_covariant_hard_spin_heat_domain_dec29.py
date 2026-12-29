from sympy import symbols,I,Matrix,expand,diff,Rational as Q
from itertools import product,combinations
from functools import lru_cache
from math import factorial,prod
x=symbols('x0:4',real=True);log,cc=symbols('logR C_IR')
e=[tuple(int(i==j) for i in range(4)) for j in range(4)]
n=(-I,-1,0,0);m=(0,0,I,-1);pn=(I/2,Q(-1,2),0,0);pm=(0,0,-I/2,Q(-1,2))
directions=e+[n,m];N=4;M=5
def dot(a,b):return sum(z*w for z,w in zip(a,b))
def der(P,i):return expand(sum(directions[i][a]*diff(P,x[a]) for a in range(4)))
@lru_cache(None)
def logD(ds):
 if not ds:return log
 # return sum after setting R=1; internally denom power
 return expand(sum(logTerms(ds).values()))
@lru_cache(None)
def logTerms(ds):
 if not ds:return {}
 if len(ds)==1:return {1:2*dot(directions[ds[0]],x)}
 P=logTerms(ds[:-1]);i=ds[-1];out={}
 for k,F in P.items():
  out[k]=out.get(k,0)+der(F,i)
  out[k+1]=out.get(k+1,0)-2*k*dot(directions[i],x)*F
 return {k:expand(v) for k,v in out.items() if v!=0}
@lru_cache(None)
def mixpoly(k,pdir,ds):
 # ds tuple endpoint x=0,y=1 and direction idx
 p=pn if pdir==N else pm
 PX=dot(p,x);val=0
 for mask in product((0,1),repeat=len(ds)):
  ps=[d for i,d in enumerate(ds) if mask[i]]
  ls=[d for i,d in enumerate(ds) if not mask[i]]
  a=sum(t==0 for t,j in ps);b=len(ps)-a
  h=k-b
  if h<a or h<0:continue
  fac=Q(1,factorial(k+1))*Q(factorial(h),factorial(h-a))*factorial(b)*prod(dot(p,directions[j]) for t,j in ps)
  if not fac:continue
  LD=logD(tuple(sorted(j for t,j in ls)))
  val+=fac*PX**(h-a)*(-1)**sum(t for t,j in ls)*LD
 return expand(val)
sig=[Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),Matrix([[1,0],[0,-1]])]
Z=Matrix.zeros(2);Id=Matrix.eye(2)
def mat(l,r):return Z.row_join(l).col_join(r.row_join(Z))
G=[mat(-I*s,I*s) for s in sig]+[mat(Id,Id)]
Gn=sum((n[i]*G[i] for i in range(4)),Matrix.zeros(4)); Gm=sum((m[i]*G[i] for i in range(4)),Matrix.zeros(4))
# each mixed covariance stripped g/(8π²) color, actual base log derivative
@lru_cache(None)
def line1(a,b,beta,i,k,pdir,hard):
 # F_ab(x), X_beta(y), hard derivatives at y
 val=0
 for rho in range(4):
  for c,sg,gamma in [(a,1,G[b]),(b,-1,G[a])]:
   fac=sg*(G[rho]*gamma)[beta,i]
   if fac:val+=fac*mixpoly(k,pdir,tuple(sorted(((0,c),(1,rho))+tuple((1,h) for h in hard))))
 return expand(val)
@lru_cache(None)
def line2(alpha,j,k,pdir,curv):
 # f(y) X_alpha(x), hard curvature extra derivative y
 val=0
 for rho in range(4):
  for d,sg,gamma in [(N,1,Gm),(M,-1,Gn)]:
   fac=sg*(G[rho]*gamma)[alpha,j]
   if fac:val+=fac*mixpoly(k,pdir,tuple(sorted(((1,d),(0,rho))+tuple((1,h) for h in curv))))
 return expand(val)
@lru_cache(None)
def sphere(P):
 from sympy import Poly
 out=0
 for powers,c in Poly(expand(P),*x).terms():
  if any(k%2 for k in powers):continue
  k=sum(powers)//2
  fac=Q(1,prod(4+2*i for i in range(k)))
  for p in powers:fac*=prod(range(1,p,2))
  out+=c*fac
 return expand(out)
def eps(a,b,c):
 if len({a,b,c})!=3:return 0
 t=(a,b,c);return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
def parity(cols):return (-1)**sum(cols[i]>cols[j] for i in range(len(cols)) for j in range(i+1,len(cols)))
# spin jets: (spin index, derivative directions)
xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-Q(1,12),xx,xx,(M,M)),(Q(1,6),xx,yy,(N,M)),(-Q(1,12),yy,yy,(N,N)),
    (-Q(1,6),xx,vv,(N,)),(Q(1,6),xx,zz,(M,)),(Q(1,6),yy,zz,(N,)),(-Q(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]

def H(k):return sum(Q(1,j) for j in range(1,k+1))
@lru_cache(None)
def mixedA(k,pdir,ds):
 # singular log plus actual Feynman-parameter polynomial and arbitrary common radial polynomial C_IR
 val=mixpoly(k,pdir,ds);p=pn if pdir==N else pm
 a=sum(t==0 for t,j in ds);b=len(ds)-a
 h=k-b
 if h>=a and h>=0:
  fac=Q(1,factorial(k+1))*Q(factorial(h),factorial(h-a))*factorial(b)*prod(dot(p,directions[j]) for t,j in ds)
  val+=fac*dot(p,x)**(h-a)*(H(h)+H(b)-2*H(k+1)+cc)
 return expand(val)
@lru_cache(None)
def invR(ds):
 P={1:Q(1)}
 for i in ds:
  out={}
  for k,F in P.items():
   out[k]=out.get(k,0)+der(F,i)
   out[k+1]=out.get(k+1,0)-2*k*dot(directions[i],x)*F
  P={k:expand(v) for k,v in out.items() if v!=0}
 return expand(sum(P.values()))
@lru_cache(None)
def freeAF(a,curv):
 # ∂yn G0, ∂ym; all derivatives y sign
 return expand((-1)**(len(curv)+1)*(m[a]*invR(tuple(sorted((N,)+curv)))-n[a]*invR(tuple(sorted((M,)+curv)))))
@lru_cache(None)
def mixedAX(a,beta,i,k,pdir,hard):
 val=0
 for rho in range(4):
  fac=(G[rho]*G[a])[beta,i]
  if fac:val+=fac*mixedA(k,pdir,tuple(sorted(((1,rho),)+tuple((1,h) for h in hard))))
 return expand(val)

from itertools import permutations
@lru_cache(None)
def freeAFD(a,curv,mu):
 return expand((-1)**(len(curv)+1)*(m[a]*invR(tuple(sorted((N,)+curv+(mu,))))-n[a]*invR(tuple(sorted((M,)+curv+(mu,))))))
@lru_cache(None)
def mixedAXD(a,beta,i,k,pdir,hard,mu):
 val=0
 for rho in range(4):
  fac=(G[rho]*G[a])[beta,i]
  if fac:val+=fac*mixedA(k,pdir,tuple(sorted(((1,rho),(0,mu))+tuple((1,h) for h in hard))))
 return expand(val)

@lru_cache(None)
def contact(ds,P):
 # normalized to 2π²; derivative distribution of R^-1 on homogeneous polynomial P (degree m−2)
 if not P or len(ds)<2:return Q(0)
 from sympy import Poly
 P=expand(P)
 if Poly(P,*x).total_degree()!=len(ds)-2:
  print('unexpected degree',ds,P);raise AssertionError()
 # pair against P e^-R; punctured radial average zero for harmonic derivative.
 Qp=P
 for i in ds:Qp=expand(der(Qp,i)-2*dot(directions[i],x)*Qp)
 out=0
 for powers,c in Poly(Qp,*x).terms():
  if any(k%2 for k in powers):continue
  j=sum(powers)//2
  fac=Q(1,prod(4+2*i for i in range(j)))
  for p in powers:fac*=prod(range(1,p,2))
  out+=c*fac*Q(factorial(j),2)
 return expand((-1)**len(ds)*out)
# freeAF contact y signs incl additional derivative at u if supplied.
def Fc(a,curv,extra,P):
 mult=(-1)**(len(curv)+1)
 ds0=tuple(sorted((N,)+curv+extra))
 ds1=tuple(sorted((M,)+curv+extra))
 return expand(mult*(m[a]*contact(ds0,expand(P))-n[a]*contact(ds1,expand(P))))

from collections import defaultdict
tt=symbols('tt',positive=True)
gammaE,pi2=symbols('EulerGamma PI2')
@lru_cache(None)
def heatDer(ds):
 P=1
 for i in ds:P=expand(der(P,i)-2*tt*dot(directions[i],x)*P)
 from sympy import Poly
 return {k[0]:v for k,v in Poly(P,tt).terms()}
def FcHeat(a,curv,extra,P):
 out=defaultdict(lambda:Q(0))
 for d,fac in [(N,m[a]),(M,-n[a])]:
  if not fac:continue
  ds=tuple(sorted((d,)+curv+extra))
  for k,Qp in heatDer(ds).items():
   out[k]+=(-1)**(len(curv)+1)*fac*sphere(expand(Qp*P))
 return dict(out)

yyv=symbols('y0:4',real=True);q,theta=symbols('q theta',real=True)
@lru_cache(None)
def uvPoly(k,pdir,ds):
 p=pn if pdir==N else pm
 P=dot(p,tuple((1-theta)*x[i]+theta*yyv[i] for i in range(4)))**k/factorial(k)
 for ep,i in ds:
  v=x if ep==0 else yyv
  P=expand(sum(directions[i][a]*diff(P,v[a]) for a in range(4))+
       (-2 if ep==0 else 2)*q*dot(directions[i],tuple(x[a]-yyv[a] for a in range(4)))*P)
 return expand(P.subs({y:0 for y in yyv}))
@lru_cache(None)
def uvW(a,beta,i,k,pdir,hard,mu):
 val=0
 for rho in range(4):
  fac=(G[rho]*G[a])[beta,i]
  if fac:
   ds=tuple(sorted(((1,rho),)+tuple((1,h) for h in hard)+(() if mu<0 else ((0,mu),))))
   val+=fac*uvPoly(k,pdir,ds)
 from sympy import Poly
 return {ij:expand(c) for ij,c in Poly(expand(val),q,theta).terms() if c}
def FcHeatUV(a,curv,extra,W,poly):
 out=defaultdict(lambda:Q(0))
 for d,fac in [(N,m[a]),(M,-n[a])]:
  if not fac:continue
  ds=tuple(sorted((d,)+curv+extra))
  for p,Qp in heatDer(ds).items():
   for (j,k),Wjk in W.items():
    out[p,j,k]+=(-1)**(len(curv)+1)*fac*sphere(expand(Qp*Wjk*poly))
 return dict(out)

@lru_cache(None)
def uvM(alpha,j,k,pdir,curv):
 val=0
 for rho in range(4):
  for d,sg,gamma in [(N,1,Gm),(M,-1,Gn)]:
   fac=sg*(G[rho]*gamma)[alpha,j]
   if fac:val+=fac*uvPoly(k,pdir,tuple(sorted(((1,d),(0,rho))+tuple((1,h) for h in curv))))
 from sympy import Poly
 return {ij:expand(c) for ij,c in Poly(expand(val),q,theta).terms() if c}

@lru_cache(None)
def uvM0(alpha,j,k,pdir,curv):
 val=0
 for d,sg,gamma in [(N,1,Gm),(M,-1,Gn)]:
   fac=sg*gamma[alpha,j]
   if fac:val+=fac*uvPoly(k,pdir,tuple(sorted(((1,d),)+tuple((1,h) for h in curv))))
 from sympy import Poly
 return {ij:expand(c) for ij,c in Poly(expand(val),q,theta).terms() if c}
tot=defaultdict(lambda:Q(0))
for co,sp1,sp2,curv in PT:
 for hit in [0,1]:
  hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
  for F,target in enumerate(targets):
   if spect!=target:continue
   for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
    si,sd=targets[d];sj,se=targets[e0]
    poly=dot(pn if se and se[0]==N else pm,x)**len(se)/factorial(len(se))
    csum=0
    for B,C,D in product(range(3),repeat=3):
     pc=eps(B,F,D) if hit==0 else eps(F,B,D)
     sg=parity([e0,d,F] if hit==0 else [e0,F,d])
     csum+=pc*eps(C,e0,B)*eps(d,D,C)*sg
    for i in [0,1]:
     Muv=uvM0(i,si,len(sd),sd[0] if sd else N,curv)
     for nu in range(4):
      fac=G[nu][hard[0],i]*G[nu][1,sj]
      if not fac:continue
      ds=tuple(sorted(hard[1]));sg=(-1)**len(ds)
      for p,Qp in heatDer(ds).items():
       facpol=expand(co*csum*fac*sg*Qp*poly)
       for (j,k),W in Muv.items():tot[p,j,k]+=sphere(expand(facpol*W))
group=defaultdict(lambda:0)
for (p,j,k),v in tot.items():group[p,j]+=v*theta**k
print('boundary group', {k:expand(v) for k,v in group.items() if expand(v)!=0})

assert {k:expand(v) for k,v in group.items() if expand(v)!=0}=={(0,3):theta**2/36-theta/12+Q(1,18),(0,2):-2*theta**2/9+theta/3-Q(1,9),(0,1):theta**2/3,(1,2):-theta**2/36+theta/12-Q(1,18),(1,1):theta**2/9-2*theta/9}
import sympy as S
from sympy import Rational as Q
from math import factorial
t,th=S.symbols('t th',positive=True)
G={(1,4):th**2/9-th/3+Q(2,9),(1,3):-10*th**2/9+2*th-Q(8,9),(1,2):20*th**2/9-4*th/3-Q(4,9),(2,3):-th**2/9+th/3-Q(2,9),(2,2):2*th**2/3-5*th/3+Q(8,9),(2,1):-4*th**2/9+4*th/9}
GF={}
W=S.factor(sum(v*factorial(p+j)*t**p*(1-t)**(j-1) for (p,j),v in list(G.items())+list(GF.items())))
W=S.factor(W.subs(th,1-th));print(W)
print(S.limit(W,t,1))

from sympy import log,integrate,simplify
tc=1/(2*(1-th));ts=1/(1+th);tr=1/(2-th)
L1=log((1-th)/th);L2=log((1-(1-th)*t)/(th*t));L3=log((1-(1-th)*t)/(1-t));L4=log((1-th)*t/(1-t))
# positive real factors; integrate decomposed log to avoid complex branches using exact integration.
def at(poly,kind):
 return integrate(poly*kind,t)

q=1-th
def prim(n,a,b):
 if a==0:return t**(n+1)/(n+1)*(S.log(b*t)-Q(1,n+1))
 w=-S.sympify(a)/S.sympify(b)
 return (t**(n+1)-w**(n+1))*S.log(a+b*t)/(n+1)-sum(w**j*t**(n+1-j)/Q((n+1)*(n+1-j)) for j in range(n+1))
def val(n,a,b,x):
 if x==0 and a==0:return 0
 if S.simplify(a+b*x)==0:
  w=-S.sympify(a)/S.sympify(b)
  return -sum(w**j*x**(n+1-j)/Q((n+1)*(n+1-j)) for j in range(n+1))
 return prim(n,a,b).subs(t,x)
rows=S.Poly(W,t).terms()
def interval(l,r,terms):
 return sum(c*sign*(val(n,a,b,r)-val(n,a,b,l)) for (n,),c in rows for sign,a,b in terms)
one=[(1,q,0),(-1,th,0)]
two=[(1,1,-q),(-1,0,th)]
three=[(1,1,-q),(-1,1,-1)]
four=[(1,0,q),(-1,1,-1)]
# constant separate
def termone(l,r):
 return S.integrate(W,t).subs(t,r)*S.log(q/th)-S.integrate(W,t).subs(t,l)*S.log(q/th)
a= termone(0,tc)+interval(tc,ts,two)+interval(ts,1,three)
b= termone(0,ts)+interval(ts,tc,four)+interval(tc,1,three)
c= interval(tr,1,four)

# expand logs with positive arguments, group only rational factors
def groupLog(f):
 f=S.expand(S.expand_log(f,force=True))
 out={}
 for term in S.Add.make_args(f):
  logs=tuple(term.atoms(S.log))
  assert len(logs)<=1
  l=logs[0] if logs else S.Integer(1)
  out[l]=out.get(l,0)+term/l
 return {k:S.factor(v) for k,v in out.items() if S.factor(v)!=0}

ans=0
for f,L,R in [(a,0,Q(1,3)),(b,Q(1,3),Q(1,2)),(c,Q(1,2),1)]:
 z=groupLog(f); ans+=sum(S.integrate(v*k,(th,L,R)) for k,v in z.items())
ans=S.expand_log(-ans/2,force=True).expand()
print(ans,ans.evalf(18))

assert ans==-Q(29,324)
import sympy as S
from sympy import Rational as Q
from math import factorial
t,th=S.symbols('t th',positive=True)
G={(0,3):th**2/36-th/12+Q(1,18),(0,2):-2*th**2/9+th/3-Q(1,9),(0,1):th**2/3,(1,2):-th**2/36+th/12-Q(1,18),(1,1):th**2/9-2*th/9}
W=S.factor(sum(v*factorial(p+j+1)*t**p*(1-t)**(j-1) for (p,j),v in G.items()))
Z=S.factor(2*W*t*(1-t)/(1-th*t))
print(W,Z)
A=S.integrate(Z,t)
F=S.simplify(A.subs(t,1)-A.subs(t,1/(2*th)))
F=F.subs(S.log(th-1),S.log(1-th)+S.I*S.pi).expand();print(F,flush=True)
ans=S.integrate(F,(th,Q(1,2),1))
print(ans,ans.evalf(18))

assert ans==0
print('PASS genuine sequential hard-spin derivative UV domain and boundary')
