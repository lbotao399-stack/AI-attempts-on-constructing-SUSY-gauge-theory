"""Exact finite SU2-center signs, even dual cycles and stronger face threshold."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from random import Random
from collections import defaultdict,Counter
from itertools import product,combinations
here=Path(__file__).resolve().parent
pins={
 'center_quotient_covariant_transport.md':('d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'soft_gate130.md':('r130_research','aae4e7d0b04257f692db6771832032c8b73293f4'),
 'soft_gate_review130.md':('r130_research','313e15abae8a95c99af033ca1dbb79e9de4120f7')}
for name,(folder,h) in pins.items():
 p=next(p for p in [here/name,here.parent/folder/name,here.parent/'r129_leads'/'replay_repo'/'n1'/'research'/'november_d06_rotation_recovery_20261203'/name] if p.exists())
 b=p.read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,name
rng=Random(13134);checks=0;components=0
for N in [4,6,8]:
 sites=list(product(range(N),repeat=4));dirs=range(4)
 def at(x,i,a=1):return tuple((v+(a if k==i else 0))%N for k,v in enumerate(x))
 edges=[(x,i) for x in sites for i in dirs]
 faces=[(x,i,j) for x in sites for i,j in combinations(dirs,2)]
 def cup(p):
  x,i,j=p
  return [(x,i),(at(x,i),j),(at(x,j),i),(x,j)]
 def dual(p):
  x,i,j=p;k,l=[u for u in dirs if u not in (i,j)]
  return (at(at(x,k,-1),l,-1),k,l)
 assert len({dual(p) for p in faces})==len(faces)
 # even-torus parity cochain has a coboundary which is literally one on every dual face.
 def alpha(e):x,i=e;return sum(x[:i])%2
 B={p:cup(p) for p in faces}
 for p in faces:assert sum(map(alpha,B[p]))%2==1
 # Actual dual adjacency counts, and no repeated edges between two distinct faces for N>=4.
 incident=defaultdict(list)
 for f in faces:
  for e in B[f]:incident[e].append(f)
 assert all(len(v)==6 for v in incident.values())
 for f in faces[::17]:
  adj=[p for e in B[f] for p in incident[e] if p!=f]
  assert len(adj)==20 and len(set(adj))==20
 # Construct real original sign defects from coboundary of raw edges, including isolated cube cycles
 # and arbitrary nonflat signs.
 inputs=[set([edges[i]]) for i in [0,1,len(edges)//2,len(edges)-1]]
 inputs+=[{e for e in edges if rng.randrange(100)<v} for v in (1,3,30,50,70) for _ in range(3)]
 for sigma in inputs:
  D={dual(p) for p in faces if sum(e in sigma for e in B[p])%2}
  if len(sigma)==1:assert len(D)==6
  used=defaultdict(list)
  for f in D:
   for e in B[f]:used[e].append(f)
  assert all(len(v)%2==0 for v in used.values())
  seen=set()
  for root in D:
   if root in seen:continue
   C={root};stack=[root];seen.add(root)
   while stack:
    p=stack.pop()
    for e in B[p]:
     for p2 in used[e]:
      if p2 not in seen:C.add(p2);seen.add(p2);stack.append(p2)
   assert len(C)%2==0 and len(C)>=6
   assert sum(sum(map(alpha,B[p])) for p in C)%2==0
   assert all(sum(f in C for f in fs)%2==0 for fs in used.values() if fs[0] in C)
   components+=1
  assert seen==D;checks+=len(D)
# Small actual complete 3-cube sign cochain enumeration. It is a finite held-cell
# diagnostic for fiber translation, with no claim about whole physical torus probabilities.
sites=list(product(range(2),repeat=3));dirs=range(3)
def at(x,i):return tuple(v+int(k==i) for k,v in enumerate(x))
E=[(x,i) for x in sites for i in dirs if x[i]==0]; idx={e:i for i,e in enumerate(E)}
face=[]
for x in sites:
 for i,j in combinations(dirs,2):
  if x[i] or x[j]:continue
  face.append(sum(1<<idx[e] for e in ((x,i),(at(x,i),j),(at(x,j),i),(x,j))))
assert len(E)==12 and len(face)==6
syndrome=lambda sigma:sum(((sigma&f).bit_count()%2)<<k for k,f in enumerate(face))
fib=Counter(syndrome(s) for s in range(1<<12));assert len(fib)==32 and set(fib.values())=={128}
# Rational exact nonuniform plaquette penalties and conditional law.
# Use actual finite center fiber, each edge sign assigned Haar 1/2 before weighting.
for _ in range(70):
 q=[F(rng.randrange(1,9),10) for f in face]
 def weight(d):
  w=F(1)
  for k,x in enumerate(q):
   if d>>k&1:w*=x
  return w
 Zd=sum(map(weight,fib))
 Zraw=sum(weight(syndrome(s)) for s in range(1<<12))
 assert Zraw==128*Zd and F(128,Zraw)==1/Zd
 assert sum(weight(d)/Zd for d in fib)==1
 assert all(sum(weight(syndrome(s))/Zraw for s in range(1<<12) if syndrome(s)==d)==weight(d)/Zd for d in [0,3,63])
 assert sum(weight(d)/Zd for d in fib if d)==1-1/Zd
# Exact rational threshold and analytic exponential exponent margins.
a=F(143,100);c=F(2,15)
lo=1-a*a/2+a**4/24-a**6/720
k=F(15,16)*(1-c+20*((a/5)**2/2-(a/5)**4/24))
assert lo==F(100733493721151,720000000000000)>c
assert k==F(125928838399,80000000000) and 4*k-4==F(45928838399,20000000000)>2
assert 48*c-4==F(12,5)>2
print(f'PASS {len(pins)} original pins; {checks} actual dual defect faces on even tori, {components} closed connected components including genuine six-face cubes, literal all-ones coboundary and degree guards; 4096 true 3-cube sign lifts with 32 equal fibers, 70 exact nonuniform sign partition comparisons, rational threshold/margins.')
