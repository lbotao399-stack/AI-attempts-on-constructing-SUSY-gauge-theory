"""Exact finite checks of the D06 rooted two-petal supplier. No floating point."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,permutations,product
from math import factorial as fac
from collections import Counter
from pathlib import Path
from hashlib import sha1
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
root=Path(__file__).resolve().parent.parent
for rel,want in [('r124_research/prefix124.md','5358df328de61499d4754420f31b82f13e39acf2'),
                 ('r124_research/mask124.md','b975373b025512b543e4e9449a160a1122cdaecc')]:
 p=root/rel
 if p.exists(): assert blob(p)==want,(p,blob(p))
sites=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(-1,0,0),(-1,-1,0),(0,-1,0)]
A=[[int(sum(abs(x-y) for x,y in zip(p,q))==1) for q in sites] for p in sites]
assert sum(map(sum,A))==16
v=[1000,639,527,639,639,527,639]
Av=[sum(a*x for a,x in zip(row,v)) for row in A]
@lru_cache(None)
def G(x):
 l=sum(x);s=F()
 for n in range(l,41,2):
  r=(n-l)//2;cnt=0
  for i in range(r+1):
   for j in range(r-i+1):
    den=1
    for b,c in zip((i,j,r-i-j),x):den*=fac(b)*fac(b+c)
    cnt+=fac(n)//den
  s+=F(cnt,8**n)
 return s
tail=4*F(3,4)**41
rows=[sum((G(tuple(sorted(abs(x-y) for x,y in zip(p,q))))+tail)*a for q,a in zip(sites,Av))/b for p,b in zip(sites,v)]
assert all(a<F(406,100) for a in rows)
cm=lambda w:(w+1/w)/2-1
w=F(23,4);u=F(103,100);t=F(1,100)
assert F(406,800)*cm(w)+3*cm(u)<F(998,1000)
def loglb(x,n=64):
 z=(x-1)/(x+1)
 return 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
assert loglb(w)>F(1749,1000) and loglb(u)>F(29,1000)
assert F(2141,10000)*(F(1749,1000)+t/2)-4*F(1316,1000)*t*t>F(3,8)
# Taylor tail: for 0<=x<=.01 successive even terms after x²/2 have ratio <=x²/12.
assert F(1,2)/(1-t*t/12)<F(501,1000)

# Four original consecutive-clock cycles; exact oriented geometric face counting.
def add(p,q):return tuple(a+b for a,b in zip(p,q))
def neg(q):return tuple(-a for a in q)
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
def petal(p,a,b):
 ring=[p,add(p,a),add(add(p,a),b),add(p,b)]
 return {tuple(sorted((r,s))) for r,s in zip(ring,ring[1:]+ring[:1])}
def faces(E):
 out=Counter()
 for a,b in E:
  k=next(i for i in range(4) if a[i]!=b[i])
  for j in range(4):
   if j==k:continue
   for d in [e[j],neg(e[j])]:
    out[tuple(sorted([a,b,add(a,d),add(b,d)]))]+=1
 return out
def pair(p,a,b):return [faces(petal(p,a,b)),faces(petal(p,neg(a),neg(b)))]
def fprod(a,b):return sum(x*b[k] for k,x in a.items())
A0=pair((0,0,0,0),e[0],e[1]);count=0
for i,j in combinations(range(3),2):
 for b in [e[j],neg(e[j])]:
  for x in product(range(-2,3),repeat=3):
   B=pair(x+(1,),e[i],b);ff=A0+B
   assert all(fprod(a,a)==36 for a in ff)
   assert fprod(*A0)==fprod(*B)==2
   # l1 row bound (diagonal + offdiag) on incidence Gram divided by m².
   assert max(sum(fprod(a,b) for b in ff) for a in ff)<=42
   count+=1
assert count==750

# Equal nonzero true link labels can exchange root spin 2j between loops even
# without any exterior or physical charge. Concrete j=1 SO(3) matrix test:
# the symmetric traceless part of a transported vector matrix is the spin-2 summand.
def trans(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)]for r in A]
def trace(A):return sum(A[i][i] for i in range(3))
def rot(P,h):return mul(mul(h,P),trans(h))
def M(P):return [[F(P[i][j]+P[j][i],2)-F(trace(P)*(i==j),3) for j in range(3)]for i in range(3)]
def f(P,Q):return trace(mul(M(P),M(Q)))
rots=[]
for perm in permutations(range(3)):
 for s in product([-1,1],repeat=3):
  sign=(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
  if sign*s[0]*s[1]*s[2]==1:
   rots.append([[int(perm[i]==j)*s[i] for j in range(3)]for i in range(3)])
P=[[-1,0,0],[0,-1,0],[0,0,1]]
assert len(rots)==24 and f(P,P)==F(8,3)
assert all(f(rot(P,h),rot(P,h))==f(P,P) for h in rots)
assert any(f(rot(P,h),P)!=f(P,P) for h in rots)
# Exact general rooted-cycle inequality on assorted nonconstant sequences.
tested=0
for m in range(3,9):
 for js in product(range(3),repeat=m):
  k=[abs(a-b) for a,b in zip(js,js[1:])]
  r=F(js[-1])-sum(F(i,m)*x for i,x in enumerate(k,1))
  s=F(js[0])-sum(F(m-i,m)*x for i,x in enumerate(k,1))
  assert (r+s)/2>=F(sum(js),m)-F(m-1,m)*sum(k)
  tested+=1
print(f'PASS: 7 exact G A supervector rows, 750 spacetime placements, {tested} rooted labels, 24 SU(2)/center rotations; rate >3/8 at S=.2141 beta')
