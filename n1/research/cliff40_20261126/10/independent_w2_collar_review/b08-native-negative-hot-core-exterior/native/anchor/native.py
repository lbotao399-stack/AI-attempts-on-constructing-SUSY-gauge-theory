from fractions import Fraction as F
from pathlib import Path
import hashlib,json
p=Path(__file__).parent
pins={'check36.py':'0ee13ce804e15f07af3dca16a703032b708f8e175a85fbde90b8426f03fd06b1',
      'compact_ward_root.md':'30c660d449399a152378a47e540893f78cef1e4fcf55fe7f5ec86e0edd699e62'}
for a,h in pins.items(): assert hashlib.sha256((p/a).read_bytes()).hexdigest()==h
# Import only the helpers/boundary/geometry from the audited file and validate its four sources.
exec(compile((p/'check36.py').read_text().split('t=12\n',1)[0],'check36-helpers','exec'))
ONE=(F(1),F(0)); q=(F(3,5),F(4,5))
def qmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def qi(a): return (a[0],-a[1])
assert qmul(q,qi(q))==ONE and qmul(q,q)!=ONE
r=(F(0),F(1))
powers=(ONE,r,qmul(r,r),qi(r))
assert n%4==0 and qmul(powers[-1],r)==ONE
def link(x,mu):
 if mu==1 and x[0]%n in (1,12,13): return q
 if mu==2: return qmul(powers[x[1]%4], (ONE,ONE,q,ONE)[x[1]%4])
 return ONE
def path(t,dirs,x1=0):
 x=[t,x1,0,0]; prod=ONE
 for mu,s in dirs:
  if s<0: x[mu]-=1
  u=link(x,mu)
  prod=qmul(prod,u if s>0 else qi(u))
  if s>0: x[mu]+=1
 assert x==[t,x1,0,0]
 return prod
def leaves(t,a,b,x1=0):
 return [path(t,steps,x1) for steps in [[(a,1),(b,1),(a,-1),(b,-1)],
 [(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],
 [(b,-1),(a,1),(b,1),(a,-1)]]]
def clov3(t,a,b,x1=0): return sum(u[1] for u in leaves(t,a,b,x1))/2
from itertools import product
assert [clov3(0,1,2,x) for x in (0,1,2,3,35)]==[F(2),F(8,5),F(6,5),F(8,5),F(8,5)]
assert [clov3(t,0,1) for t in (0,11,12,13)]==[F(4,5),F(4,5),F(4,5),F(-4,5)]
for t,x,a,b in product(range(n),range(n),range(4),range(4)):
 if a<b and (a,b) not in ((0,1),(1,2)):assert clov3(t,a,b,x)==0
Tt=tr(T); I=eye(n)
def plus(a,s2):
 K=add(sc(I,a*a+1+s2),sc(add(T,Tt),a),-1)
 G=inv(K); out=mul(add(sc(I,a),T,-1),G)
 assert mul(K,G)==I
 return out
def Y(G,t):return (G[t][0]+G[0][t])/2,(G[t][0]-G[0][t])/2
ep=[clov3(t,0,1) for t in range(n)]
def EE(t,stationary):
 return sum(ep[x]*ep[(x+t)%n] for x in range(n))/n if stationary else ep[0]*ep[t]
def vals(m,stationary):
 a=1+m
 G0=plus(a,0);GK=plus(a+1,1)
 assert G0==inv(add(sc(I,a),Tt,-1))
 M0=F(64,25) if stationary else F(16,5); M2=F(2,25) if stationary else F(4,5)
 def row(t):
  e0,e1=Y(G0,t); b0,b1=Y(GK,t); e=EE(t,stationary)
  return (4*(e*e0+(M0*e0+M2*b0)),4*((M0*e1+M2*b1)-e*e1),-4*e*e1,4*e*e0,
          4*(e*e1+(M0*e1+M2*b1)),4*((M0*e0+M2*b0)-e*e0))
 C=row(12);H=row(13);L=row(11)
 c1,c2=C[:2];t1,t2,s1,s2=((H[i]-L[i])/2 for i in range(2,6))
 return s2*t1-s1*t2,c1*t2-c2*t1,(s2+2*t2)*t1-(s1+2*t1)*t2,(c1,c2,s2+2*t2,s1+2*t1,t1,t2)
out={}
for label,st in [('native',False),('origin_spatial_averaged',True)]:
 rows={}
 for m in (F(-1,2592),F(-1,1000000),F(0),F(1,2592)):
  P,D,P2,X=vals(m,st);assert P==P2 and P!=0 and D<0; assert (P>0 if m<=F(-1,1000000) else P<0)
  rows[str(m)]={'P_exact':str(P),'D_exact':str(D),'P':float(P),'D':float(D),'amplitude':{k:[str(v),str(v)] for k,v in zip(('c1','c2','d1','d2','tau1','tau2'),X)}}
 out[label]=rows
print(json.dumps(out,indent=2))
cap=F(1,2592)
A=1-36*cap; H=1/A
y1lo=F(12,25); y1hi=F(13,25); x0=F(1,100)
assert A/(1+H)>y1lo and H/(1+A)<y1hi
assert (H-A)/(2*(1+A))<x0
Gb=plus(F(2),1)
for t in (11,12,13):assert max(map(abs,Y(Gb,t)))+cap<F(1,500)
for st in (False,True):
 M0=F(64,25) if st else F(16,5);M2=F(2,25) if st else F(4,5)
 e11,e12,e13=(EE(t,st) for t in (11,12,13))
 assert e11>0 and e13<0
 c1hi=4*((M0+abs(e12))*x0+M2*F(1,500))
 c2lo=4*((M0-e12)*y1lo-M2*F(1,500))
 tau1lo=2*(e11-e13)*y1lo
 tau2hi=2*(e11-e13)*x0
 assert c2lo>0 and tau1lo>0
 dupper=c1hi*tau2hi-c2lo*tau1lo
 assert dupper<F(-24,100) if st else dupper<F(-6)
 print('whole-cap D upper',st,dupper,float(dupper))
