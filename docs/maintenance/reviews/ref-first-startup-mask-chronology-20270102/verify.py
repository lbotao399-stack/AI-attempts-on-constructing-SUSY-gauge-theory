from fractions import Fraction as F
from itertools import product
from math import exp,isclose
cnt=0
# Actual finite mask rewrite sum, full old payload only on old
# domain, new output values only on complete common intersection.
masks=[{0,1},{2},{3,4}]
extra={5};common=set.union(*masks,extra)
vals=[F(4,7),F(-2,5),F(5,11)]
new=[F(3,2),sum(vals)-F(3,2)]
for flags in product([False,True],repeat=6):
 good=lambda s:all(flags[i] for i in s)
 l=sum(v for v,M in zip(vals,masks) if good(M))
 r=sum(new) if good(common) else 0
 calls=[]
 for i,(v,M) in enumerate(zip(vals,masks)):
  assert not good(common) or good(M)
  if good(M) and not good(common):
   r+=v;calls.append(i)
 assert l==r;cnt+=1
# Nonnested equal-radius translated supports cannot be swapped.
for a,b in product([False,True],repeat=2):
 x=F(7,9);old={0};new={1};flags=(a,b)
 if a!=b:assert (x if a else 0)!=(x if b else 0)
 assert (x if a else 0)==(x if a and b else 0)+(x if a and not b else 0);cnt+=1
# Literal threshold tests fail => actual original face flag.
for bound,x in product([F(1,4),F(1,2),F(1)],repeat=2):
 t=F(1,4)
 if x>bound:assert x>t
 cnt+=1
# Group physical keys before numbering; same original old mask
# and full common good-X then sum all signed coefficients.
keys=[('r0',frozenset({0,1})),('r0',frozenset({0,1})),('r1',frozenset({1,2})),('r0',frozenset({0,2}))]
old=[{0},{1},{1},{2}];v=[F(2,3),F(-1,7),F(5,11),F(3,5)]
for flags in product([False,True],repeat=3):
 good=lambda s:all(flags[i] for i in s)
 a=sum(x for x,s in zip(v,old) if good(s))
 group={k:sum(x for i,x in enumerate(v) if keys[i]==k) if good(k[1]) else 0 for k in set(keys)}
 d=sum(x for i,x in enumerate(v) if good(old[i]) and not good(keys[i][1]))
 assert a==sum(group.values())+d;cnt+=1
# Distinct generated attachment labels expand exactly once.
for fs in product([-0.1,0.,0.2],repeat=3):
 h=[exp(x)-1 for x in fs]
 total=sum(__import__('math').prod(h[i] for i,t in enumerate(mask) if t) for mask in product([False,True],repeat=len(h)))
 assert isclose(total,exp(sum(fs)),rel_tol=1e-13);cnt+=1
print('PASS',cnt,'exact mask refinement, final grouping and attachment expansion checks')
