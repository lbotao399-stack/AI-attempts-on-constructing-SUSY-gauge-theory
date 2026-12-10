"""Exact original spatial NB return certificate, and true SU(2) harmonic threshold fixtures."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from pathlib import Path
from hashlib import sha1
from math import factorial
here=Path(__file__).resolve().parent
for n,b in {'r123_research/signed123.md':'f1d90fae9eadd10df40b50ccddfdfe054cd8d5aa',
 'r123_research/gate123.md':'c53d66161dbd8bcf0feae3b930ba43552916b1ed',
 'r123_research/path123.md':'b56e24193e3bbef297c0a73a3e98905a9ca1f3e8',
 'r122_research/temporal122.md':'10432944961d05af15cff8e53dbaf5e445a4510c',
 'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08'}.items():
 d=(here.parent/n).read_bytes(); assert sha1(f'blob {len(d)}\0'.encode()+d).hexdigest()==b
# State = terminal vertex & incoming signed coordinate (+/- 1,2,3).
q=F(13669,100000); rho=5*q
a={(1,0,0,1):1}; counts=[]; maxima=[]
for k in range(1,15):
 b=defaultdict(int)
 for (*xyz,t),v in a.items():
  for i in (-3,-2,-1,1,2,3):
   if i==-t:continue
   p=xyz.copy();p[abs(i)-1]+=1 if i>0 else -1
   b[(*p,i)]+=v
 a=b;assert sum(a.values())==5**k
 counts.append((a.get((1,0,0,1),0),a.get((0,0,0,-1),0)))
 maxima.append(max(a.values()))
row=sum(q**k*(x+y) for k,(x,y) in enumerate(counts,1))
tail=F(maxima[-1],5**14)*rho**15/(1-rho)
assert maxima[-1]==6928876 and row==F(7313682344678965619369983018640488500756302755298792406778950803841,2500000000000000000000000000000000000000000000000000000000000000000000)
assert 339*(row+2*tail)<F(9998,10000)
x=F(58285,10000);p=60
expupper=sum(x**k/factorial(k) for k in range(p))+x**p/factorial(p)/(1-x/(p+1))
assert expupper<340 and x*F(6434,100000)>F(3,8)
# Actual SU(2)=S^3 projectors. For a homogeneous monomial of total degree d,
# Δ_{S^3}=Δ_R4−E(E+2). Spin k eigenvalue is −4k(k+1).
Z=(0,0,0,0)
def tidy(p):return {m:a for m,a in p.items() if a}
def scl(p,a):return tidy({m:v*a for m,v in p.items()})
def plus(*pp):
 out=defaultdict(F)
 for p in pp:
  for m,v in p.items():out[m]+=v
 return tidy(out)
def prodp(p,q):
 z=defaultdict(F)
 for m,a in p.items():
  for n,b in q.items():z[tuple(x+y for x,y in zip(m,n))]+=a*b
 return tidy(z)
def var(i):return {tuple(int(k==i) for k in range(4)):F(1)}
def lap(p):
 out=defaultdict(F)
 for m,v in p.items():
  d=sum(m);out[m]-=v*d*(d+2)
  for i,b in enumerate(m):
   if b>=2:
    n=list(m); n[i]-=2;out[tuple(n)]+=v*b*(b-1)
 return tidy(out)
def pw(p,j,top):
 for k in range(top+1):
  if k!=j:p=scl(plus(lap(p),scl(p,4*k*(k+1))),F(1,4*(k*(k+1)-j*(j+1))))
 return p
def ev(p,x):return sum(a*mult(t**i for t,i in zip(x,m)) for m,a in p.items())
def mult(v):
 z=1
 for x in v:z*=x
 return z
v=list(map(var,range(4)));a,b,c,d=v
def bil(p,q,n=1):return scl(prodp(p,q),n)
# Quaternion conjugation, actual adjoint Wilson hopping matrices on the active link.
R=[[plus(bil(a,a),bil(b,b),bil(c,c,-1),bil(d,d,-1)),plus(bil(b,c,2),bil(a,d,-2)),plus(bil(b,d,2),bil(a,c,2))],
   [plus(bil(b,c,2),bil(a,d,2)),plus(bil(a,a),bil(b,b,-1),bil(c,c),bil(d,d,-1)),plus(bil(c,d,2),bil(a,b,-2))],
   [plus(bil(b,d,2),bil(a,c,-2)),plus(bil(c,d,2),bil(a,b,2)),plus(bil(a,a),bil(b,b,-1),bil(c,c,-1),bil(d,d))]]
# Product R(g) C R(g) with a real fixed rotation C cycling the three colors.
# Componentwise contraction w/ an endpoint Wilson hop. This tests true harmonics,
# not torus weights; no sampling of the Wilson ensemble or transfer claimed.
pts=[tuple(F(x,y) for x in xs) for xs,y in [((1,0,0,0),1),((1,1,1,1),2),((2,-1,2,0),3),((4,1,-2,2),5)]]
assert all(sum(z*z for z in pt)==1 for pt in pts)
tests=0; nonzero=set()
for i,j,h1,h2 in [(0,1,2,0),(1,0,0,1),(2,2,1,1),(0,0,2,1),(0,0,1,2),(1,2,0,2),(1,0,2,2),(2,2,1,0),(0,0,0,0)]:
 p=plus(*(prodp(R[i][k],R[(k+1)%3][j]) for k in range(3)))
 hop=R[h1][h2];ps=[pw(p,k,2) for k in range(3)]
 for J in (1,2):
  hp=prodp(hop,p);up=plus(*ps[J:])
  comm=plus(prodp(hop,up),scl(plus(*(pw(hp,o,3) for o in range(J,4))),-1))
  for o in range(4):
   lhs=pw(comm,o,3);rhs=plus(*(scl(pw(prodp(hop,t),o,3),int(k>=J)-int(o>=J)) for k,t in enumerate(ps)))
   for pt in pts:
    z=ev(lhs,pt);assert z==ev(rhs,pt)
    if o not in (J-1,J):assert z==0
    elif z:nonzero.add((J,o))
    tests+=1
assert nonzero=={(1,0),(1,1),(2,1),(2,2)}
# Global cutoff labels at an arbitrary other link and changed endpoint coordinate.
t=0
for J in (1,2,3):
 for old,new,other in product(range(5),repeat=3):
  if abs(old-new)>1:continue
  a=max(old,other)>=J;b=max(new,other)>=J
  if a!=b:assert other<J and {old,new}=={J-1,J}
  t+=1
print(f'PASS 5 input blobs; 14-step NB counts {counts}; 339 R_upper={float(339*(row+2*tail)):.9f}; physical threshold 0.06434β; {tests} exact actual adjoint/SU(2) spectral endpoint values; {t} global boundary fixtures.')
# Exclusive-grade sieve, rather than wrongly counting every crossed threshold
# as an independent bit. Toy physical placement rule: one named hot site on
# each of two clocks, with exact-grade sum reaching a budget.
def evaltags(t):
 return any(t[i] and t[k] and t[i]+t[k]>=4 for i in (0,1,2) for k in (3,4))
def subv(t,b):return tuple(m if (b>>i)&1 else 0 for i,m in enumerate(t))
def submasks(b):
 s=b
 while True:
  yield s
  if s==0:break
  s=(s-1)&b
graded=0
for t in product(range(4),repeat=5):
 hot=sum((int(bool(m))<<i) for i,m in enumerate(t))
 full=small=0
 for b in submasks(hot):
  c=sum((-1)**(b.bit_count()-s.bit_count())*int(evaltags(subv(t,s))) for s in submasks(b))
  assert abs(c)<=2**b.bit_count() and (not c or evaltags(subv(t,b)))
  full+=c
  if b.bit_count()<=3:small+=c
 assert full==evaltags(t) and (hot.bit_count()>3 or small==full)
 graded+=1
print(f'PASS {graded} complete exclusive-grade Boolean charts, exact witness and truncation tests.')
