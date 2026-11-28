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
 if mu==1 and x[0]%n in (1,14): return q
 if mu==2: return (ONE,r,ONE,qi(r))[x[1]%4]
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
assert [clov3(0,1,2,x) for x in (0,1,2,3,35)]==[2,0,-2,0,0]
assert [t for t in range(n) if clov3(t,0,1)]==[0,2,13,15]
for t,x,a,b in product(range(n),range(n),range(4),range(4)):
 if a<b and (a,b) not in ((0,1),(1,2)):assert clov3(t,a,b,x)==0
Tt=tr(T); I=eye(n)
a=F(2)
K=add(sc(I,a*a+2),sc(add(T,Tt),a),-1)
G=mul(add(sc(I,a),T,-1),inv(K))
def ys(t):return (G[t][0]+G[0][t])/2,(G[t][0]-G[0][t])/2
Bg=4*(ys(11)[1]-ys(13)[1])
assert Bg>0
vals=[]
for h in (F(1,10000),F(1,2)):
 q=((1-h*h)/(1+h*h),2*h/(1+h*h))
 ep=[clov3(t,0,1) for t in range(n)]
 E={t:sum(ep[x]*ep[(x+t)%n] for x in range(n))/n for t in (11,12,13)}
 assert E[13]-E[11]==q[1]**2/F(12)
 Eg=E[13]-E[11]
 # Bg uses same source/sink spatial average; overlap E–B vanishes by distinct spatial p.
 assert Eg>0
 assert (Bg>6000*Eg) if h<F(1,10) else (2000*Bg<Eg)
 vals.append(dict(h=str(h),electric=float(Eg),magnetic=float(Bg),ratio=float(Bg/Eg),E12=str(E[12])))
print(json.dumps(vals,indent=2))
# Real native equal-weight translation orbit, same gauge drawn for both replicas.
h=F(1,2);q=((1-h*h)/(1+h*h),2*h/(1+h*h))
ep=[clov3(t,0,1) for t in range(n)]
phase=ys(11)[1]-ys(13)[1]
cwords=[]
for j,x in product(range(n),range(4)):
 a=ep[j]*(ep[(j+13)%n]-ep[(j+11)%n])
 b=2*clov3(j,1,2,x)**2 * phase
 words=(ep[j]*ep[(j+13)%n],-ep[j]*ep[(j+11)%n],
     -2*clov3(j,1,2,x)**2*ys(11)[1],2*clov3(j,1,2,x)**2*ys(13)[1])
 assert a-b==sum(words)
 cwords.append(words)
n0=len(cwords)
one=sum(sum(w) for w in cwords)/n0
same=sum(sum(a*b for a in w for b in w) for w in cwords)/n0
indep=sum(sum(w)*sum(z) for w in cwords for z in cwords)/(n0*n0)
assert same==sum(sum(w)**2 for w in cwords)/n0
assert indep==one*one and same>2*indep
print(json.dumps(dict(scope='native fixed positive-HP orbit test only; no thermal RMS eval',N=n,
 replicas_coupled_same_gauge=float(same),wrong_independent_gauge=float(indep),
 exact_ratio=float(same/indep),mean=float(one),word_pairs=16)))
