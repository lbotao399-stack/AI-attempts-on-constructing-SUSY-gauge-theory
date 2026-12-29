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
  val+=fac*dot(p,x)**(h-a)*(cc+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0))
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
assert len(groupII)==8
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
def H(k,j=1):return sum(Q(1,i**j) for i in range(1,k+1))
print('punctured coefficients',sum(v*factorial(k) for k,v in a.items()),sum(v*factorial(k) for k,v in b.items()))
da=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in a.items()))
db=expand(sum(-Q(1,2)*v*factorial(k)*(H(k)-gammaE) for k,v in b.items()))
dlog=expand(sum(-Q(1,4)*v*factorial(k)*((H(k)-gammaE)**2+pi2/6-H(k,2)) for k,v in b.items()))
print('heat radial differences A',da,'Bconst',db,'Blog',dlog,'finite total',expand(da+dlog))

assert a=={3:-Q(37,81),4:Q(4,81),2:Q(2,3)} and b=={3:Q(25,27),4:-Q(4,27),2:-Q(1)}
assert db==Q(1,9) and expand(da+dlog)==Q(16,27)-2*gammaE/9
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

assert list(map(expand,tot))==[-Q(2,9),(cc+log)/108-Q(11,648)]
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

assert expand(total)==-Q(13,108)*(cc+log)-Q(1,648)
@lru_cache(None)
def uvM(alpha,j,k,pdir,curv):
 val=0
 for rho in range(4):
  for d,sg,gamma in [(N,1,Gm),(M,-1,Gn)]:
   fac=sg*(G[rho]*gamma)[alpha,j]
   if fac:val+=fac*uvPoly(k,pdir,tuple(sorted(((1,d),(0,rho))+tuple((1,h) for h in curv))))
 from sympy import Poly
 return {ij:expand(c) for ij,c in Poly(expand(val),q,theta).terms() if c}
tot=defaultdict(lambda:Q(0));a=defaultdict(lambda:Q(0))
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
    for i in [2,3]:
     Mreg=line2(i,si,len(sd),sd[0] if sd else N,curv)
     Muv=uvM(i,si,len(sd),sd[0] if sd else N,curv)
     for rho,nu in product(range(4),repeat=2):
      fac=(G[rho]*G[nu])[hard[0],i]*G[nu][1,sj]
      if not fac:continue
      ds=tuple(sorted((rho,)+hard[1]));sg=(-1)**len(ds)
      for p,Qp in heatDer(ds).items():
       facpol=expand(co*csum*fac*sg*Qp*poly)
       if Mreg:a[p]+=sphere(expand(facpol*Mreg))
       for (j,k),W in Muv.items():tot[p,j,k]+=sphere(expand(facpol*W))
print('outer', {k:expand(v) for k,v in a.items() if expand(v)!=0})
group=defaultdict(lambda:0)
for (p,j,k),v in tot.items():group[p,j]+=v*theta**k
print('inner group', {k:expand(v) for k,v in group.items() if expand(v)!=0})

groupSeq={k:expand(v) for k,v in group.items() if expand(v)!=0};assert {k:expand(v) for k,v in a.items() if expand(v)!=0}=={1:Q(1,3),2:-Q(1,6)}
def freeAFHeat(a,curv):
 out=defaultdict(lambda:0)
 for d,fac in [(N,m[a]),(M,-n[a])]:
  if fac:
   ds=tuple(sorted((d,)+curv))
   for p,P in heatDer(ds).items():out[p]+=(-1)**len(ds)*fac*P
 return {k:expand(v) for k,v in out.items() if expand(v)!=0}
tot=defaultdict(lambda:Q(0))
for co,sp1,sp2,curv in PT:
 for hit in [0,1]:
  hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
  for F,target in enumerate(targets):
   if spect!=target:continue
   for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
    si,sd=targets[d];sj,se=targets[e0]
    poly=dot(pn if se and se[0]==N else pm,x)**len(se)/factorial(len(se))*dot(pn if sd and sd[0]==N else pm,x)**len(sd)/factorial(len(sd))
    k=len(sd)+len(se)
    csum=0
    for B,C,D in product(range(3),repeat=3):
     pc=eps(B,F,D) if hit==0 else eps(F,B,D)
     sg=parity([e0,d,F] if hit==0 else [e0,F,d])
     csum+=pc*eps(C,D,B)*eps(d,e0,C)*sg
    for nu in range(4):
     Fs=freeAFHeat(nu,curv)
     for rho,sigma,lam in product(range(4),repeat=3):
      fac=(G[rho]*G[nu]*G[sigma]*G[lam])[hard[0],si]*G[lam][1,sj]
      if not fac:continue
      ds=tuple(sorted((rho,)+hard[1]));sg=(-1)**len(ds)
      for p,PF in Fs.items():
       for q,PS in heatDer(ds).items():
        Qp=expand(co*csum*fac*sg*PF*PS)
        tot[k,0,p,q]+=sphere(expand(Qp*diff(poly,x[sigma])))
        tot[k,1,p,q]+=sphere(expand(Qp*x[sigma]*poly))
print('tot', {k:expand(v) for k,v in tot.items() if expand(v)!=0})

assert not {k:expand(v) for k,v in tot.items() if expand(v)!=0}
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

tt=symbols('tt',positive=True)
from sympy import Poly
@lru_cache(None)
def heatDer(ds):
 W=1
 for i in ds:W=expand(der(W,i)-2*tt*dot(directions[i],x)*W)
 return {k[0]:v for k,v in Poly(W,tt).terms()}
tot=defaultdict(lambda:Q(0))
for co,fs in allrows:
 gauges=[i for i,x in enumerate(fs) if x[0]=='g'];spins=[i for i,x in enumerate(fs) if x[0]=='s']
 for j in gauges:
  other=next(i for i in gauges if i!=j)
  _,A,pol,ds=fs[j];_,D,nu,dg=fs[other]
  sj,dA=targets[A]
  if ds!=dA:continue
  Bfac=sum(directions[pol][i]*G[i][1,sj] for i in range(4))
  if not Bfac:continue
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
   order=[color for idx,color in sorted([(j,A),(k,d),(spec,F)])]
   sign=delta_sign*parity(order)
   poly=dot(pn if si==2 else pm,x)**len(de)/factorial(len(de))
   Gnu=sum((directions[nu][i]*G[i] for i in range(4)),Matrix.zeros(4))
   for rho in range(4):
    fac=(G[rho]*Gnu)[beta,si]
    if not fac:continue
    for p,Aheat in heatDer(dg).items():
     for q,Bheat in heatDer(tuple(sorted((rho,)+dh))).items():
      tot[p,q]+=co*Bfac*col*sign*(-1)**(len(dg)+1+len(dh))*fac*sphere(expand(Aheat*Bheat*poly))
print('heat endpoint', {k:expand(v) for k,v in tot.items() if expand(v)!=0})

assert {k:expand(v) for k,v in tot.items() if expand(v)!=0}=={(0,1):Q(1,6),(0,2):-Q(1,18)}

from sympy import integrate,log as Ln,oo,simplify
z=symbols('z',positive=True)
def inner(p,j):
 if j==0:return factorial(p)*(Ln((z+1)/z)-sum(Q(1,h)/(z+1)**h for h in range(1,p+1)))
 return factorial(p)*(factorial(j-1)/z**j-sum(Q(factorial(j+h-1),factorial(h))/(z+1)**(j+h) for h in range(p+1)))
def missing(group):
 L=0;R=0
 for (p,j),pol in group.items():
  F=integrate(pol,theta)
  M=expand(F.subs(theta,z)-F.subs(theta,0)+F.subs(theta,1)-F.subs(theta,1-z))
  Full=F.subs(theta,1)-F.subs(theta,0)
  k=z**(j-1)*inner(p,j)/2
  L+=k*M;R+=k*Full
 return simplify(integrate(simplify(L),(z,0,Q(1,2)))+integrate(simplify(R),(z,Q(1,2),oo)))
JII=missing(groupII);JS=missing(groupSeq)
assert simplify(JII-(-Q(8,27)+2*Ln(3)/9))==0
assert JS==-Q(11,162)
# heat IR means check
for k in range(3):
 for h in range(k+1):
  bb=Q(factorial(h)*factorial(k-h),factorial(k+1))
  pol=z**h*(1-z)**(k-h)
  r=integrate(pol*Ln(1-z),(z,0,Q(1,2)))+integrate(pol*Ln(z),(z,Q(1,2),1))
  expected=Ln(2)-1+(Q(1,24) if k==2 and h in [0,2] else -Q(1,12) if k==2 else 0)
  assert simplify(r/bb-expected)==0
# common-heat primitive coefficient finite total (bracket in −g²/(256π²)):
# log/c_IR subtotal after using C=gammaE+log2−1−2logΛ is 2*(gammaE+log2−1)/9.
# endpoint UV+IR shift = −4log2/9+1/9.
# sequential yu outer +1/12 and inner JS; yv zero; factorized zero by previous exact check.
answer=simplify(2*(gammaE+Ln(2)-1)/9+Q(5,108)+(Q(16,27)-2*gammaE/9)+JII+(-4*Ln(2)/9+Q(1,9))+Q(1,12)+JS)
assert simplify(answer-(Q(20,81)+2*Ln(Q(3,2))/9))==0
print('PASS common scalar heat primitive finite residual',answer)
