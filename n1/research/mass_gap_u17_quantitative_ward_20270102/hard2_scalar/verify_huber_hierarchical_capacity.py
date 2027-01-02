"""Exact deterministic capacity/entropy geometry checks (not physical kernel data)."""
from fractions import Fraction as F
from random import Random
r=Random(20270102)
# Synthetic counterexample to l1=>l∞ from old row-only bound.
for L in (3,5,7):
    assert L**4*F(1,L**2)==L**2>1
# Actual hierarchy extraction on explicit 1D-progressing but wandering paths,
# embedded in 4D; exact finite nested scales, moderate L for diagnostics only.
def d(x,y):return max(abs(a-b) for a,b in zip(x,y))
def build(path,k,R):
    x=path[0];end=next(i for i,p in enumerate(path) if d(p,x)>=R[k])
    path=path[:end+1]
    if not k:return [(x,)]
    mid=next(i for i,p in enumerate(path) if 2*d(p,x)>=R[k])
    return [ (x,)+z for z in build(path,k-1,R)] + [(x,)+z for z in build(path[mid:],k-1,R)]
for _ in range(40):
    L=[r.randrange(4,7) for j in range(3)]; R=[2]
    for l in L:R.append(R[-1]*l)
    # monotone first coordinate, arbitrary bounded-step transverse wander
    path=[(0,0,0,0)]
    while path[-1][0]<R[-1]:
      x,y,z,w=path[-1]
      if r.randrange(4)==0:path.append((x,y+r.choice((-1,1)),z,w))
      else:path.append((x+1,y,z,w))
    leaves=build(path,3,R)
    assert len(leaves)==8 and len({p[-1] for p in leaves})==8
    for i,p in enumerate(leaves):
      for q in leaves[i+1:]:
        k=next((j for j,(x,y) in enumerate(zip(p,q)) if x!=y),len(p)-1)
        # Each first distinct child center lies at half its parent scale.
        assert d(p[k],q[k])>=R[len(R)-k]/2
        assert d(p[-1],q[-1])>0
# Repeat with actual admissible large ratios, 4D true parent-lift geometry.
for _ in range(8):
    L=[r.randrange(24,28),r.randrange(24,28)]; R=[8]
    for l in L:R.append(R[-1]*l)
    path=[(0,0,0,0)]
    while path[-1][0]<R[-1]:
      x,y,z,w=path[-1]
      if r.randrange(4)==0:path.append((x,y+r.choice((-1,1)),z,w))
      else:path.append((x+1,y,z,w))
    leaves=build(path,2,R); vs=[p[-1] for p in leaves]
    assert len(set(vs))==4
    assert all(d(x,y)>=R[1]/4 for i,x in enumerate(vs) for y in vs[i+1:])
    for x in vs:
      for rr in (1,R[0],R[1],R[2]):
        assert sum(d(x,y)<=rr for y in vs)<=2*(1+rr)
# exact finite shell capacity algebra
for L in (4,8,16):
    lam=F(1,L**4)
    for R in range(1,10):
      shell=sum(F(1,2**d)*L*(R+d+2) for d in range(100))
      assert lam*shell <= F(8,L**3)*(1+R)
print("PASS concentration counterexample, 48 nested actual-path extractions (8 original-ratio), exact shell-capacity price")
