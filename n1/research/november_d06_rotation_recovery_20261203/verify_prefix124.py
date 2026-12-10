"""D06 native exact finite checks; no sampling of the physical thermal state."""
from fractions import Fraction as F
from pathlib import Path
from itertools import permutations,product,combinations
from collections import Counter
from hashlib import sha1
from math import prod
import sympy as S
root=Path(__file__).resolve().parent.parent
for f,h in [('r123_research/path123.md','b56e24193e3bbef297c0a73a3e98905a9ca1f3e8'),('r123_research/distributed123.md','3a193010e4d68c13ab0bdc1f85cd63634694c4d5'),('r123_research/path_review123.md','30d306289f28635bed8a061431096b7eac748a81')]:
 b=(root/f).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# Nonabelian finite analogue of both *central actions*, exactly at every link:
# here sample noncommuting tuples, but compare over all h and all conjugacy classes.
G=list(permutations(range(3))); one=G[0]
def mul(g,h): return tuple(g[j] for j in h)
def inv(g):return tuple(g.index(i) for i in range(3))
def pre(g):
 v=[one]
 for e in g:v.append(mul(v[-1],e))
 return tuple(v[1:])
def edges(v):return tuple(mul(inv(a),b) for a,b in zip((one,)+tuple(v),v))
classes={tuple(sorted({mul(mul(g,h),inv(g)) for g in G})) for h in G}
ns=0
for indices in product(range(6),repeat=3):
 g=tuple(G[a] for a in (*indices,(sum(indices)+2)%6)); v=pre(g)
 for e in range(4):
  for cc in classes:
   raw=[]; suffix=[]; pref=[]; star=[]
   for h in cc:
    w=list(g);w[e]=mul(h,w[e]);raw.append(pre(w))
    suffix.append(tuple(mul(h,x) if i>=e else x for i,x in enumerate(v)))
    if e<3:
     w=list(v);w[e]=mul(h,w[e]);pref.append(edges(w))
     z=list(g);z[e]=mul(z[e],h);z[e+1]=mul(inv(h),z[e+1]);star.append(tuple(z))
   assert Counter(raw)==Counter(suffix); assert Counter(pref)==Counter(star)
   ns+=1
# Haar-sphere SU(2) exact twirl for four spin-1/2 labels at weights 1/4,...,1.
# q = exp(t/4) rational; A_i=cosh(i log q) I+sinh(i log q)*n.sigma.
I=S.eye(2); pa=[I,S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-S.I],[S.I,0]]),S.diag(1,-1)]
def dd(n):return prod(range(n,0,-2))
def moment(exps):
 if any(n%2 for n in exps):return F(0)
 return F(prod(dd(n-1) for n in exps),dd(1+sum(exps)))
for q in (S.Rational(5,4),S.Rational(2)):
 M=S.zeros(16)
 for seq in product(range(4),repeat=4):
  m=moment([seq.count(i) for i in range(1,4)])
  if not m: continue
  a=prod((q**(i+1)+(1 if j==0 else -1)*q**(-i-1))/2 for i,j in enumerate(seq))
  M+=m*a*S.kronecker_product(*[pa[j] for j in seq])
 floor=(q**4+q**-4)/2/q**6 # exact last-spin twirl times three lower factors
 A=M-floor*S.eye(16)
 assert A.is_hermitian and all(A[:n,:n].det()>0 for n in range(1,17))
 # No silent inversion/intertwining on individual ordinary suffix isotypes!
 swap=S.Matrix([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]])
 op=S.kronecker_product(S.eye(4),swap)
 assert op*M!=M*op
# Star Ward conservation on genuine SU(2) tensor products: two interior
# labels couple to k. A singlet of k, four exterior spins and endpoint q
# implies 2k <= sum doubled exterior spins + doubled endpoint q.
def cg(ns):
 out={0}
 for n in ns:
  out={x for v in out for x in range(abs(v-n),v+n+1,2)}
 return out
ward=0
for a,b in product(range(5),repeat=2):
 for ex in product(range(3),repeat=4):
  for end in (0,2,4): # 0,1,2 endpoint adjoint charges
   for k in cg([a,b])&cg((*ex,end)):
    assert k<=sum(ex)+end;ward+=1
# 16 external edges are distinct K_{1,4} at all three planes, all cuts.
def shift(p,d,s,N):return tuple((z+s)%N if j==d else z for j,z in enumerate(p))
nsq=0
for N in (6,8):
 for o in product(range(N),repeat=3):
  for a,b in combinations(range(3),2):
   v=[o,shift(o,a,1,N),shift(shift(o,a,1,N),b,1,N),shift(o,b,1,N)]
   ext=[(p,shift(p,d,s,N)) for p in v for d in range(3) for s in (1,-1) if shift(p,d,s,N) not in v]
   assert len(ext)==16 and len(set(y for x,y in ext))==16 and set(Counter(x for x,y in ext).values())=={4};nsq+=1
def cm(w):return (w+1/w)/2-1
def lb(x):
 a=(x-1)/(x+1)
 return 2*sum(a**(2*i+1)/(2*i+1) for i in range(65))
def ub(x):
 a=(x-1)/(x+1)
 return lb(x)+2*a**131/(131*(1-a*a))
w=F(7127,1000);u=F(102,100);t=F(19,1000);S0=F(1905,10000)
assert cm(w)/cm(F(7128728,10**6))+cm(u)<F(9999,10000)
assert lb(u)-3*t/4>F(1,200)
assert F(196388,100000)<lb(w) and ub(F(7128729,10**6))<F(19642,10000)
assert S0*(lb(w)+t/2)-2*F(126,100)*t*t>F(3,8)
assert S0*ub(F(7128729,10**6))+8*(S0/8)**2/10 < F(3,8)
print(f'PASS {ns} nonabelian central suffix/star comparisons; two exact SU(2) 16x16 sphere twirls, positive minors, noncommutation; {ward} true CG Ward sectors; {nsq} torus stars; rational simultaneous tube, residual and hard rates.')
