"""Exact periodic geometry of the original physical parent and live mixed mask.
Not a numerical replacement for the actual full comparison hull registration.
"""
from random import Random

def d(x,y,M):
    return max(min((a-b)%M,(b-a)%M) for a,b in zip(x,y))
def parent(x,L,M,cut,offset):
    N=L*M
    return tuple((((a+2*N-1)//2-cut[j])%N+offset[j])//L%M for j,a in enumerate(x))
def step(x,j):
    y=list(x); y[j]+=1
    return tuple(y)
rng=Random(20270102)
adj=faces=0
for L in (3,5,7):
  for M in (3,4,7):
    N=L*M
    for cut0 in range(N):
      for offset0 in range(L):
        cut=(cut0,)*4; offset=(offset0,)*4
        for a in range(-1,2*N+1):
          x=(a,0,-1,2*N-1)
          p=parent(x,L,M,cut,offset)
          q=parent(step(x,0),L,M,cut,offset)
          assert d(p,q,M)<=1
          adj+=1
          z=step(x,1); w=step(step(x,0),1)
          ps=[p,q,parent(z,L,M,cut,offset),parent(w,L,M,cut,offset)]
          assert all(d(u,v,M)<=2 for u in ps for v in ps)
          faces+=1
checks=0
for _ in range(1000):
  r=rng.randint(2,30); M=100*r+7
  pa=(0,0,0,0)
  pf=tuple(rng.randint(-2,2)%M for _ in range(4))
  # Construct a genuine frozen witness outside the active radius by
  # placing it in a direction with nonzero projected displacement.
  if pf==pa: continue
  j=next(j for j,a in enumerate(pf) if a)
  v=list(pf); sign=1 if pf[j]<=2 else -1
  v[j]=(v[j]+sign*10*r)%M; y0=tuple(v)
  assert d(pa,y0,M)>10*r and d(pf,y0,M)<=10*r
  D=r-2
  ys=[y0]
  for _ in range(8):
    y=tuple(rng.randrange(M) for _ in range(4))
    if d(pa,y,M)>10*r: ys.append(y)
  for _ in range(8):
    z=tuple((a+rng.randint(-D,D))%M for a in pf)
    assert all(d(z,y,M)>9*r for y in ys)
    assert d(z,y0,M)<=11*r<300*r<304*r
    checks+=1
print("exact parent adjacencies",adj,"face corner tests",faces,"mixed hull anchor checks",checks)
