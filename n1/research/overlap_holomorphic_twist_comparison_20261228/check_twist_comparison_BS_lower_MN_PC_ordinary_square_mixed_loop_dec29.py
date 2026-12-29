from sympy import symbols,I,Matrix,expand,diff,Rational as Q
from itertools import product,combinations
from functools import lru_cache
from math import factorial,prod
x=symbols('x0:4',real=True);log=symbols('logR')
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
 val=expand(val);assert not val.has(log)
 return val
@lru_cache(None)
def line2(alpha,j,k,pdir,curv):
 # f(y) X_alpha(x), hard curvature extra derivative y
 val=0
 for rho in range(4):
  for d,sg,gamma in [(N,1,Gm),(M,-1,Gn)]:
   fac=sg*(G[rho]*gamma)[alpha,j]
   if fac:val+=fac*mixpoly(k,pdir,tuple(sorted(((1,d),(0,rho))+tuple((1,h) for h in curv))))
 val=expand(val);assert not val.has(log)
 return val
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
cases=[
 ('M1',[(1,xx,xx,(M,)),(-1,xx,yy,(N,))],[(3,()),(3,()),(2,(N,N))]),
 ('M2',[(1,xx,yy,(M,)),(-1,yy,yy,(N,))],[(3,()),(3,(M,)),(2,(N,))]),
 ('N1',[(1,xx,zz,()),(-1,yy,uu,())],[(3,()),(3,()),(2,(N,N))]),
 ('N2',[(1,xx,vv,()),(-1,yy,zz,())],[(3,()),(3,(M,)),(2,(N,))]),
 ('PC',[(1,uu,vv,()),(-1,zz,zz,())],[(3,()),(3,(M,)),(2,(N,N))])]
expected=[-Q(32,3),Q(16),-Q(32,3),Q(32,3),Q(16,3)]
for (name,PT,targets),want in zip(cases,expected):
 print(name,flush=True)
 total=0
 for co,sp1,sp2,curv in PT:
  for hit in [0,1]:
   hard=[sp1,sp2][hit];spect=[sp1,sp2][1-hit]
   for F,target in enumerate(targets):
    if spect!=target:continue
    for d,e0 in [(d,e0) for d,e0 in product(range(3),repeat=2) if len({d,e0,F})==3]:
     si,sd=targets[d]; sj,se=targets[e0]
     # d from F_cur(x) against hard P spin, e0 from f_P(y) against hard current spin.
     csum=0
     for A,B,C in product(range(3),repeat=3):
      col=eps(B,F,C) if hit==0 else eps(F,B,C)
      # replacement spin order [e,d,F] if P hit first else [e,F,d]
      sg=parity([e0,d,F] if hit==0 else [e0,F,d])
      csum+=col*eps(d,A,B)*eps(e0,C,A)*sg
     if csum==0:continue
     val=0
     for alpha in [2,3]:
      l2=line2(alpha,sj,len(se),se[0] if se else N,curv)
      if not l2:continue
      for a,b in combinations(range(4),2):
       l1=line1(a,b,hard[0],si,len(sd),sd[0] if sd else N,hard[1])
       if not l1:continue
       gam=sum((G[a]*G[b]*G[mu])[1,alpha]*x[mu] for mu in range(4))
       if gam:val+=sphere(expand(l1*l2*gam))
     val=expand(val)
     print('allocation',co,hit,F,d,e0,'color',csum,'sphere',val,flush=True)
     total+=co*csum*val
 print('total stripped g²/(8π²)^2',expand(total))
 assert expand(total)==want
 print('normalized in g^2/(32pi^2)',want/32,flush=True)
print('PASS five exact lower square tests, independently of formal full targets')
