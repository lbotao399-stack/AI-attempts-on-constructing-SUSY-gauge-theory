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
  val+=fac*dot(p,x)**(h-a)*(cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)+(Q(1,2) if k==1 else Q(5,8) if k==2 and h in [0,2] else Q(5,4) if k==2 else 0))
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
     csum+=pc*eps(e0,D,C)*eps(d,C,B)*sg
    for perm in permutations(range(3)):
     sg=parity(perm)
     for mu,nu in product(range(4),repeat=2):
      indices=[0]*3
      for j,component in enumerate(perm):indices[component]=[nu,mu,nu][j]
      bi,li,wi=indices;gb=G[bi][1,sj]
      if not gb:continue
      muW=mu if perm[0]==2 else -1
      W=uvW(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1],muW)
      pp=diff(poly,x[mu]) if perm[0]==0 else poly
      extra=(mu,) if perm[0]==1 else ()
      for ij,v in FcHeatUV(li,curv,extra,W,expand(sg*gb*pp)).items():tot[ij]+=co*csum*v
tot={k:expand(v) for k,v in tot.items() if expand(v)!=0}
print('coeff count',len(tot),tot)
# combine theta polynomial per (p,j)
group=defaultdict(lambda:0)
for (p,j,a),v in tot.items():group[p,j]+=v*theta**a
print('group',dict(group))

groupII={k:expand(v) for k,v in group.items() if expand(v)!=0}
totA=defaultdict(lambda:Q(0));totB=defaultdict(lambda:Q(0))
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
     csum+=pc*eps(e0,D,C)*eps(d,C,B)*sg
    for perm in permutations(range(3)):
     sg=parity(perm)
     for mu,nu in product(range(4),repeat=2):
      indices=[0]*3
      for j,component in enumerate(perm):indices[component]=[nu,mu,nu][j]
      bi,li,wi=indices;gb=G[bi][1,sj]
      if not gb:continue
      if perm[0]==0:
       # f' separate; no local difference near f=1.
       W=expand(mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1]));W=expand(sg*gb*W*diff(poly,x[mu]));extra=()
      elif perm[0]==1:
       W=expand(mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1]));W=expand(sg*gb*W*poly);extra=(mu,)
      else:
       W=expand(mixedAXD(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu));W=expand(sg*gb*W*poly);extra=()
      A=W.subs({log:0,cc:0});B=W.coeff(log)
      for k,v in FcHeat(li,curv,extra,A).items():totA[k]+=co*csum*v
      for k,v in FcHeat(li,curv,extra,B).items():totB[k]+=co*csum*v
a={k:expand(v) for k,v in totA.items() if expand(v)!=0};b={k:expand(v) for k,v in totB.items() if expand(v)!=0}
print('heat moments',a,b)
assert a=={3:Q(37,162),4:-Q(17,324),2:-Q(1,6)} and b=={3:Q(25,27),4:-Q(4,27),2:-1}
def H(k,j=1):return sum(Q(1,i**j) for i in range(1,k+1))
print('punctured coefficients',sum(v*factorial(k) for k,v in a.items()),sum(v*factorial(k) for k,v in b.items()))
da=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in a.items()))
db=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in b.items()))
dlog=expand(sum(-Q(1,4)*v*factorial(k)*((H(k)-gammaE)**2+pi2/6-H(k,2)) for k,v in b.items()))
print('heat radial differences A',da,'Bconst',db,'Blog',dlog,'finite total',expand(da+dlog))
assert expand(da+dlog)==Q(67,108)-2*gammaE/9

tot=[0,0]
for co,sp1,sp2,curv in PT:
 for hit in [0,1]:
  hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
  for F,target in enumerate(targets):
   if spect!=target:continue
   for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
    si,sd=targets[d];sj,se=targets[e0]
    poly=dot(pn if se and se[0]==N else pm,x)**len(se)/factorial(len(se))
    # color base order current A, P gauge D, spin vertex C.
    csum=0
    for B,C,D in product(range(3),repeat=3):
     pc=eps(B,F,D) if hit==0 else eps(F,B,D)
     sg=parity([e0,d,F] if hit==0 else [e0,F,d])
     csum+=pc*eps(e0,D,C)*eps(d,C,B)*sg
    if not csum:continue
    vals=[0,0]
    for perm in permutations(range(3)): # derivative I, J, K
     sg=parity(perm)
     for mu,nu in product(range(4),repeat=2):
      indices=[0]*3
      for j,component in enumerate(perm):indices[component]=[nu,mu,nu][j]
      bi,li,wi=indices
      gb=G[bi][1,sj]
      if not gb:continue
      if perm[0]==0:
       L=freeAF(li,curv);W=mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
       if L and W:
        p=expand(sg*gb*L*W)
        vals[0]+=sphere(expand(p*diff(poly,x[mu])))
        vals[1]+=sphere(expand(p*x[mu]*poly))
      elif perm[0]==1:
       L=freeAFD(li,curv,mu);W=mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
       if L and W:vals[0]+=sphere(expand(sg*gb*L*W*poly))
      else:
       L=freeAF(li,curv);W=mixedAXD(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu)
       if L and W:vals[0]+=sphere(expand(sg*gb*L*W*poly))
    vals=list(map(expand,vals))
    print('allocation',co,hit,F,d,e0,'color',csum,'f/r,fprime',vals,flush=True)
    for i in range(2):tot[i]+=co*csum*vals[i]
print('totals gauge cubic local-current f/r,fprime',list(map(expand,tot)))
assert list(map(expand,tot))==[-Q(2,9),cc/108+log/108+Q(7,648)]

total=0
for co,sp1,sp2,curv in PT:
 for hit in [0,1]:
  hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
  for F,target in enumerate(targets):
   if spect!=target:continue
   for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
    # d emitted mixed line; e0 current spectator
    si,sd=targets[d]; sj,se=targets[e0]
    poly=dot(pn if se and se[0]==N else pm,x)**len(se)/factorial(len(se))
    cs=[0,0]
    for B,C,E,D in product(range(3),repeat=4):
     col0=eps(E,F,D) if hit==0 else eps(F,E,D)
     sg=parity([e0,d,F] if hit==0 else [e0,F,d])
     z=col0*eps(e0,B,C)*sg
     if B==D:cs[0]+=z*eps(d,C,E)
     if C==D:cs[1]+=z*eps(d,B,E)
    if not any(cs):continue
    val=0
    for a,b in combinations(range(4),2):
     gam=sum((G[a]*G[b]*G[mu])[1,sj]*x[mu] for mu in range(4))
     if not gam:continue
     l1=freeAF(a,curv)*mixedAX(b,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
     l2=freeAF(b,curv)*mixedAX(a,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
     val+=sphere(expand((cs[0]*l1+cs[1]*l2)*gam*poly))
    val=expand(val)
    print('allocation',co,hit,F,d,e0,'color',cs,'sphere',val,flush=True)
    total+=co*val
print('total stripped',expand(total))
assert expand(total)==-13*cc/108-13*log/108-Q(37,648)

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
  val+=fac*dot(p,x)**(h-a)*(cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)+(Q(1,2) if k==1 else Q(5,8) if k==2 and h in [0,2] else Q(5,4) if k==2 else 0))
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
tot=[0,0]
for co,sp1,sp2,curv in PT:
 for hit in [0,1]:
  hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
  for F,target in enumerate(targets):
   if spect!=target:continue
   for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
    si,sd=targets[d];sj,se=targets[e0]
    poly=dot(pn if se and se[0]==N else pm,x)**len(se)/factorial(len(se))
    # color base order current A, P gauge D, spin vertex C.
    csum=0
    for B,C,D in product(range(3),repeat=3):
     pc=eps(B,F,D) if hit==0 else eps(F,B,D)
     sg=parity([e0,d,F] if hit==0 else [e0,F,d])
     csum+=pc*eps(e0,D,C)*eps(d,C,B)*sg
    if not csum:continue
    vals=[0,0]
    for perm in []: # derivative I, J, K
     sg=parity(perm)
     for mu,nu in product(range(4),repeat=2):
      indices=[0]*3
      for j,component in enumerate(perm):indices[component]=[nu,mu,nu][j]
      bi,li,wi=indices
      gb=G[bi][1,sj]
      if not gb:continue
      if perm[0]==0:
       L=freeAF(li,curv);W=mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
       if L and W:
        p=expand(sg*gb*L*W)
        vals[0]+=sphere(expand(p*diff(poly,x[mu])))
        vals[1]+=sphere(expand(p*x[mu]*poly))
      elif perm[0]==1:
       L=freeAFD(li,curv,mu);W=mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
       if L and W:vals[0]+=sphere(expand(sg*gb*L*W*poly))
      else:
       L=freeAF(li,curv);W=mixedAXD(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu)
       if L and W:vals[0]+=sphere(expand(sg*gb*L*W*poly))

    # background-gauge-fixing cubic −g/8 ε_{I A C} ∂·a^I B_ν a_ν^C.
    # if derivative on P L, divergence exactly0. Nonzero assignment derivative on W, L index= B index.
    for mu,nu in product(range(4),repeat=2):
     gb=G[nu][1,sj]
     if not gb:continue
     L=freeAF(nu,curv);W=mixedAXD(mu,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu)
     if L and W:vals[0]+=sphere(expand(gb*L*W*poly))
    vals=list(map(expand,vals))
    print('allocation',co,hit,F,d,e0,'color',csum,'f/r,fprime',vals,flush=True)
    for i in range(2):tot[i]+=co*csum*vals[i]
print('totals gauge cubic local-current f/r,fprime',list(map(expand,tot)))
assert list(map(expand,tot))==[0,0]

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
  val+=fac*dot(p,x)**(h-a)*(cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)+(Q(1,2) if k==1 else Q(5,8) if k==2 and h in [0,2] else Q(5,4) if k==2 else 0))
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
totA=defaultdict(lambda:Q(0));totB=defaultdict(lambda:Q(0))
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
     csum+=pc*eps(e0,D,C)*eps(d,C,B)*sg
    for perm in []:
     sg=parity(perm)
     for mu,nu in product(range(4),repeat=2):
      indices=[0]*3
      for j,component in enumerate(perm):indices[component]=[nu,mu,nu][j]
      bi,li,wi=indices;gb=G[bi][1,sj]
      if not gb:continue
      if perm[0]==0:
       # f' separate; no local difference near f=1.
       W=expand(mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1]));W=expand(sg*gb*W*diff(poly,x[mu]));extra=()
      elif perm[0]==1:
       W=expand(mixedAX(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1]));W=expand(sg*gb*W*poly);extra=(mu,)
      else:
       W=expand(mixedAXD(wi,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu));W=expand(sg*gb*W*poly);extra=()
      A=W.subs({log:0,cc:0});B=W.coeff(log)
      for k,v in FcHeat(li,curv,extra,A).items():totA[k]+=co*csum*v
      for k,v in FcHeat(li,curv,extra,B).items():totB[k]+=co*csum*v
    for mu,nu in product(range(4),repeat=2):
     gb=G[nu][1,sj]
     if not gb:continue
     W=expand(mixedAXD(mu,hard[0],si,len(sd),sd[0] if sd else N,hard[1],mu))
     for k,v in FcHeat(nu,curv,(),expand(gb*W.subs({log:0,cc:0})*poly)).items():totA[k]+=co*csum*v
     for k,v in FcHeat(nu,curv,(),expand(gb*W.coeff(log)*poly)).items():totB[k]+=co*csum*v
a={k:expand(v) for k,v in totA.items() if expand(v)!=0};b={k:expand(v) for k,v in totB.items() if expand(v)!=0}
print('heat moments',a,b)
assert not a and not b
def H(k,j=1):return sum(Q(1,i**j) for i in range(1,k+1))
print('punctured coefficients',sum(v*factorial(k) for k,v in a.items()),sum(v*factorial(k) for k,v in b.items()))
da=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in a.items()))
db=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in b.items()))
dlog=expand(sum(-Q(1,4)*v*factorial(k)*((H(k)-gammaE)**2+pi2/6-H(k,2)) for k,v in b.items()))
print('heat radial differences A',da,'Bconst',db,'Blog',dlog,'finite total',expand(da+dlog))

from sympy import EulerGamma, log as Ln
def Hab(a,b):
 return sum(Q(factorial(l+m-1),factorial(l)*factorial(m)*2**(l+m)) for l in range(a+1) for m in range(b+1) if l+m)
assert [Hab(0,0),Hab(1,0),Hab(2,0),Hab(1,1)]==[0,Q(1,2),Q(5,8),Q(5,4)]
d=lambda a,b:(EulerGamma+Ln(2)-Hab(a,b))/2
endpoint=8*(d(0,1)/6-d(0,2)/9)
assert expand(endpoint)==2*(EulerGamma+Ln(2))/9-Q(1,18)
combined=expand(Q(1,36)+Q(1,36)-2*(EulerGamma+Ln(2))/9+endpoint)
assert combined==0
print('PASS common vertex radial IR source replacement exact cancellation')
