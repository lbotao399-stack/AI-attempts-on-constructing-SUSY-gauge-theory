#!/usr/bin/env python3
"""Exact finite exterior owner pricing and periodic packet geometry."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations
rng=Random(143208)
def add(a,b):
 c=dict(a)
 for k,v in b.items():c[k]=c.get(k,0)+v
 return {k:v for k,v in c.items() if v}
def neg(a):return {k:-v for k,v in a.items()}
def mul(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if (i>>k)&1)
   c[i|j]=c.get(i|j,0)+sign*x*y
 return {k:v for k,v in c.items() if v}
def unit():return {0:Q(1)}
def prod(xs):
 q=unit()
 for x in xs:q=mul(q,x)
 return q
def norm(a,rho):
 return sum(abs(x)*w(mask,rho) for mask,x in a.items())
def w(mask,rho):
 z=Q(1)
 for i,r in enumerate(rho):
  if (mask>>i)&1:z*=r
 return z
def monomials(n,k):
 out=[]
 for _ in range(k):
  m=rng.choice([2,4,6] if n>=6 else [2,4])
  mask=sum(1<<i for i in rng.sample(range(n),m))
  out.append({mask:Q(rng.randrange(-6,7),rng.randrange(1,5))})
 return out
def least(m):return (m&-m).bit_length()-1
def exp_labels(labels):return prod(add(unit(),a) for a in labels)
def owner_majorant(labels,rho):
 a=[Q(0) for _ in rho]
 for z in labels:
  for m,v in z.items():a[least(m)]+=abs(v)*w(m,rho)
 p=Q(1)
 for x in a:p*=1+x
 return p
for fixture in range(300):
 n=8;rho=[Q(rng.randrange(1,9),rng.randrange(1,5)) for _ in range(n)]
 labels=monomials(n,20)
 groups=[{} for _ in range(n)]
 for z in labels:
  for m,v in z.items():groups[least(m)]=add(groups[least(m)],{m:v})
 assert exp_labels(labels)==prod(add(unit(),g) for g in groups)
 assert norm(exp_labels(labels),rho)<=owner_majorant(labels,rho)
 # Equivariant fractional owners: one copy per actual source tag, equal fractions.
 shared=[{} for _ in range(n)]
 for z in labels:
  for m,v in z.items():
   for r in range(n):
    if (m>>r)&1:shared[r]=add(shared[r],{m:v/m.bit_count()})
 assert exp_labels(labels)==prod(add(unit(),g) for g in shared)
 # arbitrary overlap of factors, signed differences; one common owner capacity
 groups=[(monomials(n,4),monomials(n,3)) for _ in range(4)]
 Fs=[add(exp_labels(a),neg(exp_labels(b))) for a,b in groups]
 xs=[z for a,b in groups for z in a+b]
 bound=owner_majorant(xs,rho)
 assert norm(prod(Fs),rho)<=2**len(Fs)*bound
 variants=Q(0)
 for k in range(len(Fs)+1):
  for ids in combinations(range(len(Fs)),k):
   variants+=norm(prod(Fs[i] for i in ids),rho)
 assert variants<=3**len(Fs)*bound
 all_variants=[(unit(),exp_labels(a),exp_labels(b),add(exp_labels(a),neg(exp_labels(b)))) for a,b in groups]
 # 1+1+1+2=5 positive absolute variant invoice before any repeated tag cancellation.
 if fixture<20:
  assert sum(norm(prod(x),rho) for x in __import__('itertools').product(*all_variants)) <= 5**len(Fs)*bound
 # exact cold split with long exterior labels, no independence
 S=exp_labels(monomials(n,3));q=exp_labels(monomials(n,2))
 W=exp_labels(monomials(n,4))
 assert add(mul(S,W),neg(q))==add(add(S,neg(q)),mul(S,add(W,neg(unit()))))
# Native periodic max-distance geometry. Fine tags are abstract fixed multiplicity.
from itertools import product
for _ in range(120):
 n=rng.randrange(3,9);r=rng.randrange(0,3);m=rng.randrange(1,5)
 sites=list(product(range(n),repeat=4))
 seeds=rng.sample(sites,m)
 def dist(a,b):return max(min(abs(x-y),n-abs(x-y)) for x,y in zip(a,b))
 def ball(x,r):
  return {tuple((v+d)%n for v,d in zip(x,ds)) for ds in product(range(-r,r+1),repeat=4)}
 anchors=set().union(*(ball(s,r) for s in seeds))
 tags=set().union(*(ball(x,1) for x in anchors))
 assert len(anchors)<=m*(2*r+1)**4
 assert len(tags)<=m*(2*(r+1)+1)**4
 assert all(len(ball(y,1)&anchors)<=3**4 for y in tags)
# positive per-share factor, independent of huge n
for k in range(200):
 a=Q(rng.randrange(0,10),rng.randrange(1,8));n=rng.randrange(0,20)
 assert 1+n*a<=(1+a)**n
print("PASS 300 exterior owner/fractional-owner/overlap/variant/cold-split fixtures; 20 all-choice variant controls; 120 periodic packet unions; 200 share-capacity controls")
