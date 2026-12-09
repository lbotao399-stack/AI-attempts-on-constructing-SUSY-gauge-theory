"""Exact finite regression, not asymptotic or Monte Carlo evidence."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod

one=(1,0,0,0); rng=Random(109)
def mul(p,q):
 a,b,c,d=p; e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(p): return (p[0],-p[1],-p[2],-p[3])
def word(xs):
 q=one
 for x in xs: q=mul(q,x)
 return q
def cay(t,j):
 v=[0,0,0]; v[j]=2*t/(1+t*t)
 return ((1-t*t)/(1+t*t),*v)
def chord2(p,q=one): return sum((x-y)**2 for x,y in zip(p,q))
def oriented(q,s): return q if s==1 else inv(q)
R=4
def step(x,d):
 y=list(x); y[d]=(y[d]+1)%R; return tuple(y)
def rim(x,i,j):
 return (((x,i),1),((step(x,i),j),1),((step(x,j),i),-1),((x,j),-1))
xs=list(product(range(R),repeat=4)); pairs=list(combinations(range(4),2))
allfaces={(x,i,j):rim(x,i,j) for x in xs for i,j in pairs}
zero=(0,0,0,0); target=(zero,0,1)
# Three edge-disjoint red squares cover three different edges of central green;
# optional fourth closes central rim and must *not* satisfy the hypothesis.
s3=[(zero,0,2),(step(zero,0),1,3),(step(zero,1),0,2)]
# third raised in 2 from y=1: first and third red lie in disjoint parallel planes.
s4=s3+[(zero,1,3)]
def geometry(s):
 e=set()
 for p in s:
  keys={x for x,_ in allfaces[p]}
  assert len(keys)==4 and not(e&keys)
  e|=keys
 return e,{p:sum(x in e for x,_ in w) for p,w in allfaces.items() if p not in s}
e3,ov3=geometry(s3); assert ov3[target]==3 and max(ov3.values())==3
_,ov4=geometry(s4); assert ov4[target]==4
# Vary local color frames by unit quaternion Q8. Additional small rational curvature
# in each stored link is possible without losing any base face margin.
basis=[tuple(int(k==j)*sgn for k in range(4)) for j in range(4) for sgn in (1,-1)]
frames={x:rng.choice(basis) for x in xs}
incident={p for p,w in allfaces.items() if any(x in e3 for x,_ in w)}
edges={x for p in incident for x,_ in allfaces[p]}; n_tests=0; max_shared=0
for d in (F(1,8),F(1,16),F(1,64)):
 r={e:word((inv(frames[e[0]]),cay(d/1024*rng.choice((-1,0,1)),rng.randrange(3)),frames[step(*e)])) for e in sorted(edges)}
 v=dict(r)
 for p in s3:
  prefix=one; actual=[]; orig=[]; beam=cay(d/7,rng.randrange(3))
  for e,s in allfaces[p]:
   q=oriented(r[e],s); new=word((inv(prefix),beam,prefix,q))
   other=word((inv(prefix),inv(beam),prefix,q))
   assert tuple(x+y for x,y in zip(oriented(new,s),oriented(other,s))) == tuple(2*beam[0]*x for x in r[e])
   prefix=mul(prefix,q); actual.append(new);orig.append(q)
   assert chord2(q,new)<=(2*d/7)**2
   v[e]=mul(oriented(new,s),cay(d*rng.choice((-1,0,1))/512,rng.randrange(3)))
  assert word(actual)==word((beam,beam,beam,beam,word(orig)))
  recovered=[]; oldprefix=one
  for q in actual:
   origq=word((inv(oldprefix),inv(beam),oldprefix,q))
   recovered.append(origq); oldprefix=mul(oldprefix,origq)
  assert recovered==orig
  assert chord2(word((beam,)*4))>=(9*d/8)**2
 for p in incident:
  w=allfaces[p]
  old=word(oriented(r[e],sgn) for e,sgn in w)
  new=word(oriented(v[e],sgn) for e,sgn in w)
  assert chord2(old)<=(d/32)**2
  assert (chord2(new)>d*d)==(p in s3)
  n_tests+=1
# Fubini/triangular whole-product-Haar permutation in finite Q8, including inversions.
images=set()
for quad in product(range(8),repeat=4):
 prefix=one; out=[]
 for ix,sg in zip(quad,[1,1,-1,-1]):
  q=oriented(basis[ix],sg)
  updated=word((inv(prefix),basis[2],prefix,q))
  assert updated in basis
  out.append(basis.index(oriented(updated,sg)))
  prefix=mul(prefix,q)
 images.add(tuple(out))
assert len(images)==8**4
# Independent second replica of selected links: exact tower in toy product kernel.
# Nonuniform two fine states; untouched edge/outside z and independent refresh of 3 bits.
nz=0
for z in (0,1):
 for chosen in range(8):
  event=tuple((chosen>>i)&1 for i in range(3)); den=num=F(0)
  for u in (0,1):
   pu=(F(2,5),F(3,5))[u]; pz=(F(1+u,4),F(3-u,4))[z]
   probs=[F(1+((u+i+z)%3),5) for i in range(3)]
   choice=lambda pat: prod(p if b else 1-p for p,b in zip(probs,pat))
   den+=pu*pz*choice(event)
   for ref in product(range(2),repeat=3):
    num+=pu*pz*choice(ref)*choice(event)
  assert num==den and den>0
  nz+=1
print(f"PASS: {len(allfaces)} periodic SU(2) face incidences; three-edge vs forbidden four-edge green rims; {n_tests} non-flat rational quaternion refresh marks, {len(images)} triangular Q8 Haar permutations (domain points), {nz} true two-draw tower fibers")
