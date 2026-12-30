from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random
# literal directed edge partition incl periodic seams and N=1
count=0
for n in range(1,10):
 first=[]; second=[]
 for x in product(range(n),repeat=4):
  s=tuple(2*v+1 for v in x)
  for i in range(4):
   t=list(s); t[i]=(t[i]+1)%(2*n)
   first.append((s,i)); second.append((tuple(t),i))
   assert s[i]%2==1 and t[i]%2==0
   assert ((t[i]+1)%(2*n)) == ((2*((x[i]+1)%n)+1)%(2*n))
 assert len(set(first))==len(set(second))==4*n**4
 assert not set(first)&set(second)
 all_links={(s,i) for s in product(range(2*n),repeat=4) for i in range(4)}
 held=all_links-set(second)
 assert set(first)<=held and len(held)==60*n**4
 count+=len(first)
# exact noncommutative Q8 group embedded in SU2; uniform counting Haar
G=list(product((-1,1),range(4)))
def mul(x,y):
 s,a=x;t,b=y
 if a==0:return(s*t,b)
 if b==0:return(s*t,a)
 if a==b:return(-s*t,0)
 return (s*t*(1 if (a,b) in ((1,2),(2,3),(3,1)) else -1),6-a-b)
def inv(x):return (x[0] if x[1]==0 else -x[0],x[1])
ct=Counter(); bad=0
for x,y,u,v,z in product(G,repeat=5):
 # two independent pairs, one unused fine link
 V,W=mul(x,y),mul(u,v); R=(x,u,z)
 ct[(R,V,W)]+=1
 assert mul(inv(x),V)==y and mul(inv(u),W)==v
 bad+=mul(V,inv(x))!=y
assert len(ct)==8**5 and set(ct.values())=={1}
assert bad>0
# continuous-style arbitrary bounded complex source with exact Gaussian integers
# Wilson-like positive weights varying across both held and coarse variables,
# verify full joint product before averaging and zero fiber.
def qmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def qadd(a,b):return (a[0]+b[0],a[1]+b[1])
def qscale(p,a):return (p*a[0],p*a[1])
def abs2(a):return a[0]**2+a[1]**2
rng=Random(915652); agg=0; zeros=0; product_fail=0; wrongden_fail=0
for _ in range(1000):
 # one Q8 pair, one held spectator; each coarse fiber 64 points
 w={}; marks={}; W={}; A={}; A1={}; A2={}
 zeroV=rng.choice(G)
 for x,y,z in product(G,repeat=3):
  V=mul(x,y)
  w[x,y,z]=0 if V==zeroV else rng.randrange(0,8)
  # bounded q1,q2 in Z[i], norms <= sqrt(2), product<=2
  q1=(rng.randrange(-1,2),rng.randrange(-1,2))
  q2=(rng.randrange(-1,2),rng.randrange(-1,2))
  marks[x,y,z]=(q1,q2)
 for V in G:
  W[V]=0; A[V]=(0,0); A1[V]=(0,0); A2[V]=(0,0)
  for x,z in product(G,repeat=2):
   y=mul(inv(x),V); p=Q(w[x,y,z],64)
   q1,q2=marks[x,y,z]; W[V]+=p
   A[V]=qadd(A[V],qscale(p,qmul(q1,q2)))
   A1[V]=qadd(A1[V],qscale(p,q1)); A2[V]=qadd(A2[V],qscale(p,q2))
  assert abs2(A[V])<=4*W[V]**2
  if W[V]==0: assert A[V]==(0,0);zeros+=1
  else: product_fail+=qscale(W[V],A[V])!=qmul(A1[V],A2[V])
 assert sum(W.values())/8==Q(sum(w.values()),512)
 # held spin Berezin scalar can be signed; use deterministic parity signs
 s={V:(1 if V[0]==1 else -1) for V in G}
 L=(0,0); L2=(0,0)
 for x,y,z in product(G,repeat=3):
  V=mul(x,y); q1,q2=marks[x,y,z]
  L=qadd(L,qscale(Q(w[x,y,z]*s[V],512),qmul(q1,q2)))
 for V in G: L2=qadd(L2,qscale(Q(s[V],8),A[V]))
 assert L==L2
 Z=sum(W[V]*s[V] for V in G)/8
 if Z:
  assert qscale(1/Z,L)==qscale(1/Z,L2)
  wrongden_fail+=qscale(1/Z,L)!=qscale(8/sum(W.values()),L2)
 agg+=1
assert product_fail and wrongden_fail
print(f'PASS {count} literal directed pairs N=1..9, full held/complement counts and wraps')
print(f'PASS {8**5} exact Q8 two-pair Haar permutation; {bad} wrong right-inverse mutations rejected')
print(f'PASS {agg} exact weighted signed mark families, {zeros} zero fibers; {product_fail} separate-marker factorization and {wrongden_fail} gauge-only denominator mutations rejected')
