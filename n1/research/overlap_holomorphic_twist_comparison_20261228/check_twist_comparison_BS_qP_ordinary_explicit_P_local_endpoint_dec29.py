from sympy import symbols,I,Matrix,expand,diff,Rational as Q
from itertools import product,combinations
from functools import lru_cache
from math import factorial,prod
from collections import defaultdict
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

@lru_cache(None)
def outerS(rho,hard):
 # derivative wrt y for G0(y-u), with stripped R^-1 at u-y.
 return (-1)**(len(hard)+1)*invR(tuple(sorted((rho,)+hard)))

# Literal ordered raw P source polynomial through degree1 (g stripped).
# field tuples: (type, color, polarization_or_spin, derivative_tuple); type g or s.
def adder(L): 
 out=defaultdict(lambda:Q(0))
 for co,fs in L:out[fs]+=co
 return [(v,k) for k,v in out.items() if v]
def mulp(A,B):return adder([(a*b,X+Y) for a,X in A for b,Y in B])
def pp_der(poly,i):
 return adder([(co,fs[:j]+((t,c,p,tuple(sorted(d+(i,)))),)+fs[j+1:]) for co,fs in poly for j,(t,c,p,d) in enumerate(fs)])
# pair list per output color
def Dpoly(P,i):
 R=[]
 for c in range(3):
  X0,X1=P[c]
  Y1=list(pp_der(X1,i))
  for a,b in product(range(3),repeat=2):
   v=eps(c,a,b)
   if v:
    Y1 += [(Q(v,2)*co,(('g',a,i,()),)+fs) for co,fs in P[b][0]]
  R.append((pp_der(X0,i),adder(Y1)))
 return R
def spinP(jet):
 p,ds=jet
 P=[([(Q(1),(('s',c,p,()),))],[]) for c in range(3)]
 for i in ds:P=Dpoly(P,i)
 return P
def curvP(ds):
 P=[]
 for c in range(3):
  X0=[(Q(1),(('g',c,M,(N,)),)),(-Q(1),(('g',c,N,(M,)),))]
  X1=[]
  for a,b in product(range(3),repeat=2):
   if eps(c,a,b):X1.append((Q(eps(c,a,b),2),(('g',a,N,()),('g',b,M,()))))
  P.append((X0,X1))
 if ds==(N,M):
  Q1=Dpoly(Dpoly(P,N),M);Q2=Dpoly(Dpoly(P,M),N)
  return [(adder([(v/2,fs) for v,fs in A0+B0]),adder([(v/2,fs) for v,fs in A1+B1])) for (A0,A1),(B0,B1) in zip(Q1,Q2)]
 for i in ds:P=Dpoly(P,i)
 return P
# preserve original source order spin1,spin2,curvature
allrows=[]
for co,sp1,sp2,curv in PT:
 A=spinP(sp1);B=spinP(sp2);Z=curvP(curv)
 for a,b,c in product(range(3),repeat=3):
  col=eps(a,b,c)
  if not col:continue
  for k in range(3):
   allrows.extend([(co*col*v,fs) for v,fs in mulp(mulp(A[a][int(k==0)],B[b][int(k==1)]),Z[c][int(k==2)])])
allrows=adder(allrows)
print('grade1 source monomials',len(allrows))
total=0; count=0;groups=defaultdict(lambda:Q(0))
for co,fs in allrows:
 gauges=[i for i,x in enumerate(fs) if x[0]=='g'];spins=[i for i,x in enumerate(fs) if x[0]=='s']
 assert len(gauges)==len(spins)==2
 for j in gauges:
  other=next(i for i in gauges if i!=j)
  _,A,pol,ds=fs[j];_,D,nu,dg=fs[other]
  sj,dA=targets[A]
  if ds!=dA:continue
  Bfac=sum(directions[pol][i]*G[i][1,sj] for i in range(4)) # B current spin contraction
  if not Bfac:continue
  # odd q replacement at original position
  delta_sign=(-1)**sum(fs[i][0]=='s' for i in range(j))
  for k in spins:
   spec=next(i for i in spins if i!=k)
   _,F,ss,sd=fs[spec]
   if (ss,sd)!=targets[F]:continue
   _,E,beta,dh=fs[k]
   d=next((d for d in range(3) if d not in (A,F)),None)
   if A==F or d is None:continue
   si,de=targets[d]
   col=eps(d,D,E)
   if not col:continue
   # final outgoing odd order by slot positions
   order=[color for idx,color in sorted([(j,A),(k,d),(spec,F)])]
   sign=delta_sign*parity(order)
   # soft X polynomial
   poly=dot(pn if si==2 else pm,x)**len(de)/factorial(len(de))
   # remaining P gauge direction ν, derivatives dg, and hard spin derivative dh, both root y
   gauge=(-1)**len(dg)*invR(dg)
   val=0
   Gnu=sum((directions[nu][i]*G[i] for i in range(4)),Matrix.zeros(4))
   for rho in range(4):
    fac=(G[rho]*Gnu)[beta,si]
    if fac:val+=fac*sphere(expand(gauge*outerS(rho,dh)*poly))
   val=expand(val)
   if val:
    count+=1
    v=expand(co*Bfac*col*sign*val)
    total+=v;groups[(len(ds),len(dg),len(dh),A,F,d)]+=v
print('nonzero',count,'groups',[(k,expand(v)) for k,v in groups.items() if v])
print('total LOCAL P explicit source endpoint angular',expand(total))

assert expand(total)==Q(1,18)
print('PASS explicit P local endpoint source polynomial, stripped angular 1/18')
